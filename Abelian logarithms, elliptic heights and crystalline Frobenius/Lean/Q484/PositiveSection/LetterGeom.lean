import Mathlib

namespace Q484.PositiveSection

theorem letterGeom (u b J : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Real.log (1 / (1 / R^u)) ≤ (u : ℝ) * R ∧
    Real.log (b : ℝ) ≤ (b : ℝ) ∧ Real.log (J : ℝ) ≤ Real.log ((J : ℝ) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [one_div, one_div, inv_inv, Real.log_pow]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by linarith : 0 < R)).trans (by linarith))
      (Nat.cast_nonneg _)
  · by_cases hb : b = 0
    · simp [hb]
    · have hp : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  · by_cases hj : J = 0
    · simp [hj]
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (by linarith)

end Q484.PositiveSection
