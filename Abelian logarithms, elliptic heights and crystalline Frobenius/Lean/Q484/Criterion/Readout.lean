import Mathlib

namespace Q484.Criterion

open Matrix MvPolynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The cleared expression in lines 1328–1335, defined even at singular matrices. -/
noncomputable def readout (f : MvPolynomial ι R) (r : ℕ)
    (S : Matrix ι ι R) (v : ι → R) : R :=
  ∑ d ∈ f.support, f.coeff d * S.det ^ (r - d.sum (fun _ n => n)) *
    d.prod (fun i n => (-(S.adjugate *ᵥ v) i) ^ n)

/-- The evaluation step of the universal vector extension argument. -/
theorem readout_neg_mulVec (f : MvPolynomial ι R) (r : ℕ)
    (S : Matrix ι ι R) (z : ι → R) (hr : f.totalDegree ≤ r) :
    readout f r S (-(S *ᵥ z)) = S.det ^ r * MvPolynomial.eval z f := by
  unfold readout
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.sum (fun _ n => n) ≤ r :=
    le_trans (Finset.le_sup (f := fun e : ι →₀ ℕ => e.sum (fun _ n => n)) hd) hr
  have hp : d.prod (fun i n => (-(-(S.det • z)) i) ^ n) =
      S.det ^ d.sum (fun _ n => n) * ∏ i ∈ d.support, z i ^ d i := by
    simp only [Pi.neg_apply, neg_neg, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finsupp.prod, Finsupp.sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hp, ← mul_assoc, mul_assoc (f.coeff d), ← pow_add, Nat.sub_add_cancel h]
  ac_rfl

end Q484.Criterion
