import Mathlib

namespace Q484.Signed
open MvPolynomial
open scoped Classical
variable {F ι W V : Type*} [CommRing F]

theorem cm_mark_shear_mv_degree_mul (P Q : Polynomial (MvPolynomial W (MvPolynomial V F)))
    {A B : ℕ} (hP : ∀ k d, ((P.coeff k).coeff d).totalDegree ≤ A)
    (hQ : ∀ k d, ((Q.coeff k).coeff d).totalDegree ≤ B)
    (k : ℕ) (d : W →₀ ℕ) :
    (((P * Q).coeff k).coeff d).totalDegree ≤ A + B := by
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [MvPolynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hP i.1 j.1) (hQ i.2 j.2)))

private theorem cm_mark_shear_mv_degree_one (k : ℕ) (d : W →₀ ℕ) :
    (((1 : Polynomial (MvPolynomial W (MvPolynomial V F))).coeff k).coeff d).totalDegree ≤ 0 := by
  rw [Polynomial.coeff_one]
  split
  · rw [MvPolynomial.coeff_one]
    split <;> simp
  · simp

theorem cm_mark_shear_mv_degree_pow (P : Polynomial (MvPolynomial W (MvPolynomial V F)))
    (t : ℕ) {A : ℕ} (hP : ∀ k d, ((P.coeff k).coeff d).totalDegree ≤ A)
    (k : ℕ) (d : W →₀ ℕ) :
    (((P^t).coeff k).coeff d).totalDegree ≤ A*t := by
  induction t generalizing k d with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    exact cm_mark_shear_mv_degree_one _ _
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ]
    exact cm_mark_shear_mv_degree_mul _ _ ih hP k d

theorem cm_mark_shear_mv_degree [Fintype ι]
    (P : ι → Polynomial (MvPolynomial W (MvPolynomial V F)))
    (t : ι → ℕ) {A : ℕ} (hP : ∀ i k d, (((P i).coeff k).coeff d).totalDegree ≤ A)
    (k : ℕ) (d : W →₀ ℕ) :
    (((∏ i, (P i)^(t i)).coeff k).coeff d).totalDegree ≤ A*(∑ i, t i) := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on generalizing k d with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Nat.mul_zero]
    exact cm_mark_shear_mv_degree_one _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.mul_add]
    exact cm_mark_shear_mv_degree_mul _ _ (cm_mark_shear_mv_degree_pow _ _ (hP i)) ih k d

end Q484.Signed
