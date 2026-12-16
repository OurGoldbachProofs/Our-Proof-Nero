import Mathlib

namespace Q484.Scales

/-- A rectangular coefficient bound, including zero-dimensional spaces. -/
theorem euclidean_opNorm_le {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (A : Matrix μ ν ℂ) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
      (Fintype.card μ : ℝ) * Fintype.card ν * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  have row (i : μ) :
      ‖A.mulVec x.ofLp i‖ ^ 2 ≤ (Fintype.card ν * B ^ 2) * ‖x‖ ^ 2 := by
    have ht : ‖A.mulVec x.ofLp i‖ ≤ ∑ j, B * ‖x.ofLp j‖ := by
      unfold Matrix.mulVec dotProduct
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    rw [EuclideanSpace.norm_sq_eq x]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ν => B) (fun j => ‖x.ofLp j‖)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖A.mulVec x.ofLp i‖ ^ 2) ≤ _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card μ : ℝ) * Fintype.card ν ≤
      ((Fintype.card μ : ℝ) * Fintype.card ν)^2 := by
    have hnat : ∀ n : ℕ, n ≤ n^2 := by
      intro n
      cases n with
      | zero => simp
      | succ n => nlinarith
    exact_mod_cast hnat (Fintype.card μ * Fintype.card ν)
  calc
    _ = ((Fintype.card μ : ℝ) * Fintype.card ν) * (B^2 * ‖x‖^2) := by ring
    _ ≤ ((Fintype.card μ : ℝ) * Fintype.card ν)^2 * (B^2 * ‖x‖^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end Q484.Scales
