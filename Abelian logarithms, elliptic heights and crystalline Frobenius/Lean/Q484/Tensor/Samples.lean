import Mathlib

namespace Q484.Tensor

open Polynomial

variable {K I J M : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/- Lines 795–809. The same nodes are used in every coordinate. -/
theorem samplePower (v : J → K) (hv : Function.Injective v) (x : K)
    (n : ℕ) (hn : n < Fintype.card J) :
    x ^ n = ∑ j, v j ^ n * (Lagrange.basis Finset.univ v j).eval x := by
  have hd : (X ^ n : Polynomial K).degree < (Finset.univ : Finset J).card := by
    rw [degree_X_pow, Finset.card_univ]
    exact_mod_cast hn
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv.injOn hd)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X] using h

theorem sampleMonomial (v : J → K) (hv : Function.Injective v) (x : I → K)
    (n : I → ℕ) (hn : ∀ i, n i < Fintype.card J) :
    (∏ i, x i ^ n i) = ∑ j : I → J, (∏ i, v (j i) ^ n i) *
      ∏ i, (Lagrange.basis Finset.univ v (j i)).eval (x i) := by
  calc
    _ = ∏ i, ∑ j, v j ^ n i * (Lagrange.basis Finset.univ v j).eval (x i) :=
      Finset.prod_congr rfl fun i _ => samplePower v hv (x i) (n i) (hn i)
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]

/-- Apply to the monomial expansion of each entry after taking tensor powers.
The coefficients of the grid formula depend only on the nodes and target. -/
theorem samplePolynomial (v : J → K) (hv : Function.Injective v) (x : I → K)
    (s : Finset M) (c : M → K) (n : M → I → ℕ)
    (hn : ∀ m ∈ s, ∀ i, n m i < Fintype.card J) :
    (∑ m ∈ s, c m * ∏ i, x i ^ n m i) =
      ∑ j : I → J, (∑ m ∈ s, c m * ∏ i, v (j i) ^ n m i) *
        ∏ i, (Lagrange.basis Finset.univ v (j i)).eval (x i) := by
  simp only [Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [sampleMonomial v hv x (n m) (hn m hm), Finset.mul_sum]
  simp only [mul_assoc]

end Q484.Tensor
