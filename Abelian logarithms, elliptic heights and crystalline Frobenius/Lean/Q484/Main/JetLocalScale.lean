import Q484.Criterion.DiscTensorScale

namespace Q484.Main
open Filter Q484.Scales Q484.Criterion

theorem jet_local_scale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n : ℕ) {a E f : ℝ} (ha : 0 < a) (hf : E+2 ≤ f) :
    ∀ᶠ i in atTop,
    let R := smoothR (seq i)
    let P := precision a (seq i) (deg i)
    let m := (seq i : ℝ)*R^E
    0 ≤ m ∧ 0 ≤ P ∧ m*((n:ℝ)+1) ≤ (seq i:ℝ)*R^f ∧ m*n ≤ 10*P := by
  filter_upwards [discTensorScale scale n f ha, (smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop ((n:ℝ)+1))] with i h hr
  intro R P m
  have hr' : (n:ℝ)+1 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hr1) _)
  have hsize : m*((n:ℝ)+1) ≤ (seq i:ℝ)*R^f := by
    refine (mul_le_mul_of_nonneg_left hr' hm).trans ?_
    unfold m
    rw [mul_assoc, ← Real.rpow_add_one (by linarith : R ≠ 0)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (Nat.cast_nonneg _)
  have hbound : (seq i:ℝ)*R^f ≤ P := h.1
  have hp := (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hr1) _)).trans hbound
  exact ⟨hm, hp, hsize, by linarith⟩

end Q484.Main
#print axioms Q484.Main.jet_local_scale
