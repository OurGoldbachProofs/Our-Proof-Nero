import Mathlib

namespace Q484.Signed
open Polynomial

variable {K ι : Type*} [CommRing K] [Fintype ι] {N : ℕ}

theorem cm_shear_monomial_degree (P : ι → Polynomial K) (t : ι → ℕ)
    (hp : ∀ i, (P i).natDegree ≤ 2) :
    (∏ i, (P i)^(t i)).natDegree ≤ 2 * ∑ i, t i := by
  rw [Finset.mul_sum]
  apply (natDegree_prod_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  generalize t i = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (hp i))

theorem cm_shear_monomial_eval (P : ι → Polynomial K) (t : ι → ℕ) (x : ι → K)
    (hx : ∀ i, (P i).eval 1 = x i) :
    (∏ i, (P i)^(t i)).eval 1 = ∏ i, (x i)^(t i) := by
  simp only [eval_prod, eval_pow, hx]

theorem cm_shear_coeff_sum (P : Polynomial K) (hN : P.natDegree ≤ N) :
    (∑ k ∈ Finset.range (N+1), P.coeff k) = P.eval 1 := by
  rw [eval_eq_sum_range' (p := P) (n := N+1) (Nat.lt_succ_of_le hN)]
  simp

theorem cm_shear_monomial_sum (P : ι → Polynomial K) (t : ι → ℕ) (x : ι → K)
    (hp : ∀ i, (P i).natDegree ≤ 2) (hx : ∀ i, (P i).eval 1 = x i)
    (hN : 2 * (∑ i, t i) ≤ N) :
    (∑ k ∈ Finset.range (N+1), (∏ i, (P i)^(t i)).coeff k) = ∏ i, (x i)^(t i) := by
  rw [cm_shear_coeff_sum _ ((cm_shear_monomial_degree P t hp).trans hN)]
  exact cm_shear_monomial_eval P t x hx

theorem cm_shear_convolution_sum (P Q : Polynomial K)
    (hN : P.natDegree + Q.natDegree ≤ N) :
    (∑ k ∈ Finset.range (N+1), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      P.coeff ij.1 * Q.coeff ij.2) = P.eval 1 * Q.eval 1 := by
  simpa only [coeff_mul, eval_mul] using
    cm_shear_coeff_sum (P*Q) (natDegree_mul_le.trans hN)

theorem cm_shear_monomial_convolution (P : ι → Polynomial K) (t : ι → ℕ) (x : ι → K)
    (Q : Polynomial K) (hp : ∀ i, (P i).natDegree ≤ 2)
    (hx : ∀ i, (P i).eval 1 = x i) (hN : Q.natDegree + 2 * (∑ i, t i) ≤ N) :
    (∑ k ∈ Finset.range (N+1), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      Q.coeff ij.1 * (∏ i, (P i)^(t i)).coeff ij.2) = Q.eval 1 * ∏ i, (x i)^(t i) := by
  rw [cm_shear_convolution_sum Q _ ((Nat.add_le_add_left
    (cm_shear_monomial_degree P t hp) _).trans hN), cm_shear_monomial_eval P t x hx]

theorem cm_shear_monomial_coeff_sum [DecidableEq ι] {J : ℕ}
    (P : ι → Polynomial (MvPolynomial ι K)) (t : ι → ℕ) (d : ι →₀ ℕ)
    (hp : ∀ i, (P i).natDegree ≤ 2) (hx : ∀ i, (P i).eval 1 = MvPolynomial.X i)
    (ht : (∑ i, t i) ≤ J) :
    (∑ k ∈ Finset.range (2*J+1),
      ((∏ i, (P i)^(t i)).coeff k).coeff d) =
      if d = Finsupp.equivFunOnFinite.symm t then (1 : K) else 0 := by
  have he : Finsupp.indicator Finset.univ (fun i _ => t i) =
      Finsupp.equivFunOnFinite.symm t := by
    ext i
    simp
  rw [← MvPolynomial.coeff_sum,
    cm_shear_monomial_sum P t MvPolynomial.X hp hx (Nat.mul_le_mul_left 2 ht),
    MvPolynomial.coeff_prod_X_pow, he]

end Q484.Signed
