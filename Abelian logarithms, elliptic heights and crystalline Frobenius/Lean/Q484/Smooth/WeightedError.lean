import Mathlib

namespace Q484.Smooth

/-- Error of a finite weighted station sum, with independent errors in
the scalar coefficients and the matrix entries. -/
theorem weighted_error {κ I J : Type*} (s : Finset κ) (w v : κ → ℂ)
    (D A : κ → Matrix I J ℂ) {ε δ B : ℝ}
    (hw : ∀ k ∈ s, ‖w k‖ ≤ 1) (hv : ∀ k ∈ s, ‖w k - v k‖ ≤ ε)
    (hd : ∀ k ∈ s, ∀ i j, ‖D k i j - A k i j‖ ≤ δ)
    (ha : ∀ k ∈ s, ∀ i j, ‖A k i j‖ ≤ B) (i : I) (j : J) :
    ‖(∑ k ∈ s, w k • D k) i j - (∑ k ∈ s, v k • A k) i j‖ ≤
      (s.card : ℝ) * (δ + ε * B) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ s, (δ + ε * B) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [show w k * D k i j - v k * A k i j =
        w k * (D k i j - A k i j) + (w k - v k) * A k i j by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hw k hk)).trans (hd k hk i j)
      · exact mul_le_mul (hv k hk) (ha k hk i j) (norm_nonneg _)
          ((norm_nonneg _).trans (hv k hk))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Q484.Smooth
