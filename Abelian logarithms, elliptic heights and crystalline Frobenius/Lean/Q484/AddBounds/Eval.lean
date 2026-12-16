import Mathlib

namespace Q484.AddBounds

/-- On a normalized affine chart, every monomial has norm at most one. -/
theorem aeval_norm_le {ι K L : Type*} [Field K] [NormedField L] [Algebra K L]
    (p : MvPolynomial ι K) (x : ι → L) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖MvPolynomial.aeval x p‖ ≤ ∑ d ∈ p.support, ‖algebraMap K L (p.coeff d)‖ := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  rw [MvPolynomial.aeval_monomial, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  change ‖∏ i ∈ d.support, x i ^ d i‖ ≤ 1
  rw [norm_prod]
  have h : (∏ _i ∈ d.support, (1 : ℝ)) = 1 := by simp
  refine le_trans ?_ h.le
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

end Q484.AddBounds
