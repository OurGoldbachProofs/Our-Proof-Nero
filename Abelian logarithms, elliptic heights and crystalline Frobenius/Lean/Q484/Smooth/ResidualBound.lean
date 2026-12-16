import Q484.Compression.CorrectionBounds

namespace Q484.Smooth

/-- Lines 529–534. The residual prior to factorization, in original bases. -/
theorem residual_entry_bound {X I : Type*} [Fintype X] [DecidableEq X]
    {U M T : ℕ} (L : Matrix I X ℂ) (f : X → ℂ) (R : Matrix X I ℂ) (D : Matrix I I ℂ)
    (hX : Fintype.card X ≤ 2 ^ U) (hL : ∀ r s, ‖L r s‖ ≤ 2 ^ M)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hR : ∀ r s, ‖R r s‖ ≤ 2 ^ M)
    (hD : ∀ r s, ‖D r s‖ ≤ 2 ^ T) (r s : I) :
    ‖(L * Matrix.diagonal f * R - D) r s‖ ≤ 2 ^ (2 * U + 2 * M + T + 1) := by
  have hdiag : ∀ x y, ‖Matrix.diagonal f x y‖ ≤ 1 := by
    intro x y
    by_cases h : x = y
    · subst y
      simpa using hf x
    · simp [Matrix.diagonal_apply, h]
  refine (Compression.correction_entry_bound L _ R D hL hdiag hR hD r s).trans ?_
  have hcard : (Fintype.card X : ℝ) ≤ 2 ^ U := by exact_mod_cast hX
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hmain : (Fintype.card X : ℝ)^2 * 2^M * 1 * 2^M ≤
      (2 : ℝ) ^ (2 * U + 2 * M) := by
    rw [pow_add, two_mul U, two_mul M, pow_add, pow_add, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq]; exact pow_le_pow_left₀ (by positivity) hcard 2) (by positivity)
  rw [pow_succ (2 : ℝ) (2 * U + 2 * M + T), mul_two]
  exact add_le_add (hmain.trans (pow_le_pow_right₀ hp (by omega)))
    (pow_le_pow_right₀ hp (by omega))

end Q484.Smooth
