import Q484.Compression.ProjectedRank
import Q484.Compression.ProperProduct

namespace Q484.Compression
open MvPolynomial Matrix

variable {I σ : Type*} (d : I → ℕ) (J : ℕ) (e : I → σ →₀ ℕ)
    (p : MvPolynomial σ ℂ)

theorem retained_mul_entry (i j : {i // d i < J}) :
    properRestriction d J (polyMatrix e (polyMul p)) i j =
      (p * monomial (e j.val) 1).coeff (e i.val) := rfl

theorem retained_mul_coeff [DecidableEq σ] (i j : {i // d i < J}) :
    properRestriction d J (polyMatrix e (polyMul p)) i j =
      if e j.val ≤ e i.val then p.coeff (e i.val - e j.val) else 0 := by
  rw [retained_mul_entry, mul_comm, coeff_monomial_mul']
  simp

theorem retained_mul_action [Fintype I] (v : {i // d i < J} → ℂ)
    (i : {i // d i < J}) :
    (properRestriction d J (polyMatrix e (polyMul p)) *ᵥ v) i =
      (p * ∑ j : {i // d i < J}, monomial (e j.val) (v j)).coeff (e i.val) := by
  rw [Finset.mul_sum, coeff_sum]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : monomial (e j.val) (v j) = v j • monomial (e j.val) (1 : ℂ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  change (p * monomial (e j.val) 1).coeff (e i.val) * v j = _
  rw [h, mul_smul_comm, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm _ (v j)]

end Q484.Compression

