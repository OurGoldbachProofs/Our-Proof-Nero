import Mathlib

namespace Q484.Stopping

/-- Squared Euclidean operator bound. For a square n-by-n matrix
the passage from entries to operator norm costs at most a factor n. -/
theorem euclidean_entry_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (R : ℝ) (h : ∀ i j, ‖A i j‖ ≤ R) (x : J → ℂ) :
    ∑ i, ‖(A.mulVec x) i‖ ^ 2 ≤
      (Fintype.card I : ℝ) * Fintype.card J * R^2 * ∑ j, ‖x j‖ ^ 2 := by
  have hrow : ∀ i, ‖(A.mulVec x) i‖ ^ 2 ≤
      (Fintype.card J : ℝ) * R ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
    intro i
    have hr : ∑ j, ‖A i j‖ ^ 2 ≤ (Fintype.card J : ℝ) * R ^ 2 := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2))
    calc
      _ ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [Matrix.mulVec, dotProduct, norm_mul] using
          norm_sum_le (Finset.univ : Finset J) (fun j => A i j * x j)
      _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖A i j‖) (fun j => ‖x j‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Q484.Stopping
