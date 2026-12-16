import Q484.TraceNext.DimensionOuter

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

theorem paperState {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {c : ℝ} (hc : 1 ≤ c) :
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
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    (Fintype.card X : ℝ) ≤ (2:ℝ)^((m:ℝ)*smoothR m^c) := by
  have hb : 0 ≤ passiveBeta k d := by unfold passiveBeta; positivity
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [outer_dimensions scale hk hd,
    ((scale.U_R k 1 one_pos).const_mul_left (passiveBeta k d + k)).def h₂,
    (scale.log_R.trans scale.log_D).def one_pos,
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i dims hu hl hm hr
  intro m B N J₀ J α β P₁ F₁ nz nb G fg S qG hs hq W₀ Y₁ T₁ X
  obtain ⟨hp,_,_,ht,hlog,hcard⟩ := dims S qG hs hq
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  have hr₁ : 1 ≤ smoothR m := hr
  have hU : (passiveBeta k d + k) * (auxU k m:ℝ) ≤ log 2 * smoothR m := by
    change ‖(passiveBeta k d + k) * (auxU k m:ℝ) ^ (1:ℝ)‖ ≤
      log 2 * ‖smoothR m ^ (1:ℝ)‖ at hu
    rw [Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (smoothR_pos m).le] at hu
    exact (le_abs_self _).trans hu
  have hL : log (smoothR m) ≤ log (m:ℝ) := by
    change ‖log (smoothR m)‖ ≤ 1 * ‖log (m:ℝ)‖ at hl
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hm₁),
      abs_of_nonneg (log_nonneg hr₁)] using hl
  have hM : log (m:ℝ) ≤ m := (log_le_sub_one_of_pos hm₀).trans (by linarith)
  have hT : ((d^k*F₁.card:ℕ):ℝ) ≤ auxU k m := Nat.cast_le.mpr ht
  have hF : (F₁.card:ℝ) ≤ auxU k m :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos hd k))).trans hT
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hp'.ne' (pow_pos hN _).ne', Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have hn : log (N:ℝ) = k * log (m:ℝ) := by unfold N; rw [Nat.cast_pow, log_pow]
  rw [hn]
  refine (add_le_add (hlog.trans (mul_le_mul hF
    (mul_le_mul_of_nonneg_left (hL.trans hM) hb) (mul_nonneg hb (log_nonneg hr₁))
    (Nat.cast_nonneg _))) (mul_le_mul hT (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg k))
      (mul_nonneg (Nat.cast_nonneg k) (log_nonneg hm₁)) (Nat.cast_nonneg _))).trans ?_
  calc
    _ = (m:ℝ) * ((passiveBeta k d + k) * (auxU k m:ℝ)) := by ring
    _ ≤ (m:ℝ) * (log 2 * smoothR m ^ c) :=
      mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr₁ hc) h₂.le)) hm₀.le
    _ = _ := by ring

#print axioms paperState
end Q484.TraceNext
