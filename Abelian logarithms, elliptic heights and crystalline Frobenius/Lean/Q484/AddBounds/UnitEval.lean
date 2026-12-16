import Q484.Local.ReceivingCorrection

namespace Q484.AddBounds
open MvPolynomial

variable {ι K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L] [Algebra K L]

/-- On a normalized chart, evaluation costs at most the coefficient bound.
Only the monomial supports are required to be finite. -/
theorem bounded_eval (p : MvPolynomial ι K) (x : ι → L) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ d ∈ p.support, ‖algebraMap K L (p.coeff d)‖ ≤ B)
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖aeval x p‖ ≤ B := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_attach]
  apply Q484.Local.receiving_sum IsUltrametricDist.norm_add_le_max _ hB
  intro d
  rw [aeval_monomial, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hp d.val d.property)
  unfold Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem unit_eval (p : MvPolynomial ι K) (x : ι → L)
    (hp : ∀ d ∈ p.support, ‖algebraMap K L (p.coeff d)‖ ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖aeval x p‖ ≤ 1 :=
  bounded_eval p x 1 zero_le_one hp hx

end Q484.AddBounds

