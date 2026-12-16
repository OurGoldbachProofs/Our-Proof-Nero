import Q484.TraceNext.PaperSlice
import Q484.Compression.PhysicalCard
import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.CompareFull
open Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

private theorem principal_power {k : ℕ} (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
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

theorem principalDimension {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let total := d^k*F₁.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let I₁ := (Fin slots → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let steps := gridS k m
    0 < H₀ ∧ 0 < total ∧ Fintype.card X ≤ 2^(auxU k m/2) ∧
    total*steps+1 ≤ auxU k m := by
  have hb : 0 ≤ passiveBeta k d := by unfold passiveBeta; positivity
  let C := passiveBeta k d + ((d^k:ℕ):ℝ)*k
  filter_upwards [outer_dimensions scale hk hd, paperSlice scale hk hd,
    scale.m_top.eventually (principal_power hk (2*C) (by unfold C; positivity)),
    (scale.log_R.trans scale.log_D).def one_pos,
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    ((U_top (by omega : 0 < k)).comp scale.m_top).eventually (eventually_ge_atTop 4)]
    with i regs slice width hl hm hr hU
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG hs hq W₀ I₁ Y₁ T₁ X₀ H₀ steps
  obtain ⟨hH,_,hn,_,hlog,hcard⟩ := regs S qG hs hq
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hr₁ : 1 ≤ smoothR m := hr
  have hU' : 4 ≤ auxU k m := hU
  have hL : log (smoothR m) ≤ log (m:ℝ) := by
    change ‖log (smoothR m)‖ ≤ 1 * ‖log (m:ℝ)‖ at hl
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hm₁),
      abs_of_nonneg (log_nonneg hr₁)] using hl
  have hf : F₁.card = B^k := by
    simp only [F₁, α, β, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hn' : 1 ≤ F₁.card := by exact_mod_cast hn
  refine ⟨hH,Nat.mul_pos (pow_pos hd _) hn',?_,?_⟩
  · have h₂ : 0 < log 2 := log_pos (by norm_num)
    have hx : Q484.Scales.X m * log 2 = log (m:ℝ) := div_mul_cancel₀ _ h₂.ne'
    have hw : ((B^k:ℕ):ℝ) * C * Q484.Scales.X m ≤ ((auxU k m/2:ℕ):ℝ) := by
      have hu : auxU k m ≤ 4 * (auxU k m/2) := by omega
      have hu' : (auxU k m:ℝ) ≤ 4 * ((auxU k m/2:ℕ):ℝ) := by exact_mod_cast hu
      change ((B^k:ℕ):ℝ) * (2*C) * Q484.Scales.X m ≤ (auxU k m:ℝ)/2 at width
      linarith only [hu',width]
    change Fintype.card X₀ = H₀*N^total at hcard
    rw [hcard]
    have hN : 0 < N := NeZero.pos _
    have hH' : 0 < H₀ := hH
    suffices (H₀:ℝ)*N^total ≤ (2:ℝ)^(auxU k m/2) by exact_mod_cast this
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    calc
      _ ≤ (F₁.card:ℝ) * (passiveBeta k d * log (m:ℝ)) + (total:ℝ)*log (N:ℝ) :=
        add_le_add (hlog.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hL hb) (Nat.cast_nonneg _))) le_rfl
      _ = ((B^k:ℕ):ℝ) * C * Q484.Scales.X m * log 2 := by
        unfold total N C
        rw [Nat.cast_mul, Nat.cast_pow m, log_pow, hf, mul_assoc _ (Q484.Scales.X m) _, hx]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw h₂.le
  · have hslice : 0 < Fintype.card (sliceData H₀ total N steps) ∧
        ((total*steps:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N steps)) ≤
          (auxU k m:ℝ)/2 := slice
    have hpos : 1 ≤ (Fintype.card (sliceData H₀ total N steps):ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (sliceData H₀ total N steps) from hslice.1)
    have hh : 0 ≤ logb 2 (Fintype.card (sliceData H₀ total N steps)) :=
      div_nonneg (log_nonneg hpos) (log_nonneg (by norm_num))
    have hw : 2*((total*steps:ℕ):ℝ) ≤ (auxU k m:ℝ) := by linarith only [hslice.2,hh]
    have hw' : 2*(total*steps) ≤ auxU k m := by exact_mod_cast hw
    omega

#print axioms principalDimension
end Q484.CompareFull

