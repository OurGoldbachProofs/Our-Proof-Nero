import Q484.TraceNext.DimensionOuter

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

private theorem slice_width_of_log {H n N s : ℕ} {U : ℝ} (hH : 0 < H)
    (hs : 2^s ≤ N) (h : log (H:ℝ) + (n:ℝ)*log (N:ℝ) ≤ U/2 * log 2) :
    0 < Fintype.card (sliceData H n N s) ∧
    ((n*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H n N s)) ≤ U/2 := by
  let D := Fintype.card (sliceData H n N s)
  have hd : D = H * (N/2^s)^n := by
    simp only [D, sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hp : 0 < D := hd.symm ▸ Nat.mul_pos hH (pow_pos (Nat.div_pos hs (by positivity)) _)
  have hcount : 2^(n*s)*D ≤ H*N^n := by
    rw [hd, Nat.mul_left_comm, Nat.mul_comm n s, pow_mul, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le N (2^s)) _)
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hs
  have he := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(n*s)*D)
    (show (2:ℝ)^(n*s)*D ≤ (H:ℝ)*N^n by exact_mod_cast hcount)
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity), log_pow] at he
  refine ⟨hp,?_⟩
  change ((n*s:ℕ):ℝ) + log (D:ℝ) / log 2 ≤ U/2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  apply (mul_le_mul_iff_left₀ h₂).mp
  rw [add_mul, div_mul_cancel₀ _ h₂.ne']
  exact he.trans h

private theorem paper_slice_power {k : ℕ} (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ((⌈X m^3⌉₊^k:ℕ):ℝ) * C * X m ≤ (auxU k m:ℝ)/2 := by
  have hx : Tendsto X atTop atTop := by
    have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (a * log 2))] with m hm
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hm
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    hx.eventually (eventually_ge_atTop (2*C))] with m h₂ hc
  have h1 : 1 ≤ X m := by linarith
  have h0 : 0 ≤ X m := by linarith
  have hb : (⌈X m^3⌉₊:ℝ) ≤ X m^4 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ X m^3)).le.trans ?_
    calc
      _ ≤ X m^3 + X m^3 := add_le_add le_rfl (one_le_pow₀ h1)
      _ = X m^3 * 2 := (mul_two _).symm
      _ ≤ X m^3 * X m := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = X m^4 := (pow_succ _ 3).symm
  rw [Nat.cast_pow, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = (⌈X m^3⌉₊:ℝ)^k * (2*C) * X m := by ring
    _ ≤ (X m^4)^k * X m * X m :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hb k)
        hc (by positivity) (by positivity)) h0
    _ = X m^(4*k+2) := by rw [← pow_mul, pow_add, pow_two, mul_assoc]
    _ ≤ X m^(10*k) := pow_le_pow_right₀ h1 (by omega)
    _ ≤ _ := Nat.le_ceil _

theorem paperSlice {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (Fin k → Fin B)
    let total := d^k*F₁.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × (Fin slots → Fin N)))
    let s := gridS k m
    0 < Fintype.card (sliceData H₀ total N s) ∧
    ((total*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N s)) ≤ (auxU k m:ℝ)/2 := by
  have hb : 0 ≤ passiveBeta k d := by unfold passiveBeta; positivity
  let C := passiveBeta k d + ((d^k:ℕ):ℝ)*k
  filter_upwards [paper_box_register_dimensions scale hk hd,
    scale.grid_dyadic (by omega : 0 < k), scale.m_top.eventually
      (paper_slice_power hk C (by unfold C; positivity)),
    (scale.log_R.trans scale.log_D).def one_pos,
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i regs dy width hl hm hr
  intro m B N J₀ J P₁ F₁ total slots nz nb W₀ H₀ s
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ : 0 < m := hm
  have hr₁ : 1 ≤ smoothR m := hr
  have hr₀ := smoothR_pos m
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hJ₀ : 0 < J₀ := Nat.ceil_pos.mpr (by positivity)
  have hH : 0 < H₀ := by
    let _ := orbit_jet_nonempty d hJ₀
    let _ := orbit_jet_nonempty (F₁ᶜ).card hJ
    unfold H₀ W₀
    exact Fintype.card_pos
  have hs : 2^s ≤ N := by
    have he : (2:ℝ)^s ≤ (m:ℝ)^k :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr₁ (n := 20))).trans dy.2
    unfold N
    exact_mod_cast he
  have hL : log (smoothR m) ≤ log (m:ℝ) := by
    change ‖log (smoothR m)‖ ≤ 1 * ‖log (m:ℝ)‖ at hl
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hm₁),
      abs_of_nonneg (log_nonneg hr₁)] using hl
  have hf : F₁.card = B^k := by
    simp only [F₁, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  refine slice_width_of_log hH hs ?_
  obtain ⟨_,_,hlog⟩ := regs hH
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hx : X m * log 2 = log (m:ℝ) := div_mul_cancel₀ _ h₂.ne'
  calc
    _ ≤ (F₁.card:ℝ) * (passiveBeta k d * log (m:ℝ)) + (total:ℝ)*log (N:ℝ) :=
      add_le_add (hlog.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL hb) (Nat.cast_nonneg _))) le_rfl
    _ = ((B^k:ℕ):ℝ) * C * X m * log 2 := by
      unfold total N C
      rw [Nat.cast_mul, Nat.cast_pow m, log_pow, hf, mul_assoc _ (X m) _, hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right width h₂.le

#print axioms paperSlice
end Q484.TraceNext
