import Mathlib

namespace Q484.Smooth

/-- Bound a weighted station from the reference entries and their errors.
    Only the words included in this station require estimates. -/
theorem weighted_entry_norm {κ I : Type*} {δ B : ℝ}
    (s : Finset κ) (w : κ → ℂ) (D A : κ → Matrix I I ℂ)
    (hw : ∀ k ∈ s, ‖w k‖ ≤ 1)
    (herr : ∀ k ∈ s, ∀ i j, ‖D k i j - A k i j‖ ≤ δ)
    (ha : ∀ k ∈ s, ∀ i j, ‖A k i j‖ ≤ B) (i j : I) :
    ‖(∑ k ∈ s, w k • D k) i j‖ ≤ (s.card : ℝ) * (δ + B) := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ s, (δ + B) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw k hk)).trans ?_
      have h := (norm_add_le (D k i j - A k i j) (A k i j)).trans
        (add_le_add (herr k hk i j) (ha k hk i j))
      rwa [sub_add_cancel] at h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Q484.Smooth
