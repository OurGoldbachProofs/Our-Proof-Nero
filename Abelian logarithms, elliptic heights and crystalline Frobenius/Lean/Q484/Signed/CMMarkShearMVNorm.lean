import Mathlib

namespace Q484.Signed
open scoped Classical
variable {K ι V : Type*} [NormedField K] [IsUltrametricDist K]

theorem cm_mark_shear_mv_norm_mul (P Q : Polynomial (MvPolynomial V K)) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : ∀ k d, ‖(P.coeff k).coeff d‖ ≤ A)
    (hQ : ∀ k d, ‖(Q.coeff k).coeff d‖ ≤ B)
    (k : ℕ) (d : V →₀ ℕ) :
    ‖((P * Q).coeff k).coeff d‖ ≤ A * B := by
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB)
  intro i _
  rw [MvPolynomial.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB)
  intro j _
  rw [norm_mul]
  exact mul_le_mul (hP _ _) (hQ _ _) (norm_nonneg _) hA

private theorem cm_mark_shear_mv_norm_one (k : ℕ) (d : V →₀ ℕ) :
    ‖((1 : Polynomial (MvPolynomial V K)).coeff k).coeff d‖ ≤ 1 := by
  rw [Polynomial.coeff_one]
  split
  · rw [MvPolynomial.coeff_one]
    split <;> simp
  · simp

theorem cm_mark_shear_mv_norm_pow (P : Polynomial (MvPolynomial V K)) (t : ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ k d, ‖(P.coeff k).coeff d‖ ≤ A)
    (k : ℕ) (d : V →₀ ℕ) :
    ‖((P^t).coeff k).coeff d‖ ≤ A^t := by
  induction t generalizing k d with
  | zero =>
    rw [pow_zero, pow_zero]
    exact cm_mark_shear_mv_norm_one _ _
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact cm_mark_shear_mv_norm_mul _ _ (pow_nonneg hA _) hA ih hP k d

theorem cm_mark_shear_mv_norm [Fintype ι] (P : ι → Polynomial (MvPolynomial V K))
    (t : ι → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ i k d, ‖((P i).coeff k).coeff d‖ ≤ A)
    (k : ℕ) (d : V →₀ ℕ) :
    ‖((∏ i, (P i)^(t i)).coeff k).coeff d‖ ≤ A^(∑ i, t i) := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on generalizing k d with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact cm_mark_shear_mv_norm_one _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact cm_mark_shear_mv_norm_mul _ _ (pow_nonneg hA _) (pow_nonneg hA _)
      (cm_mark_shear_mv_norm_pow _ _ hA (hP i)) ih k d

end Q484.Signed

