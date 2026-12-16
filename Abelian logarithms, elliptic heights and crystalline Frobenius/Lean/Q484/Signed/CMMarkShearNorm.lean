import Mathlib

namespace Q484.Signed

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]

theorem cm_mark_shear_norm_mul (P Q : Polynomial K) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : ∀ n, ‖P.coeff n‖ ≤ A) (hQ : ∀ n, ‖Q.coeff n‖ ≤ B) (n : ℕ) :
    ‖(P * Q).coeff n‖ ≤ A * B := by
  rw [Polynomial.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB)
  intro i _
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hA

private theorem cm_mark_shear_norm_one (n : ℕ) :
    ‖(1 : Polynomial K).coeff n‖ ≤ 1 := by
  by_cases h : n = 0 <;> simp [Polynomial.coeff_one, h]

theorem cm_mark_shear_norm_pow (P : Polynomial K) (t : ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ n, ‖P.coeff n‖ ≤ A) (n : ℕ) :
    ‖(P^t).coeff n‖ ≤ A^t := by
  induction t generalizing n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact cm_mark_shear_norm_one _
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact cm_mark_shear_norm_mul _ _ (pow_nonneg hA _) hA ih hP n

theorem cm_mark_shear_norm [Fintype ι] (P : ι → Polynomial K) (t : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ i n, ‖(P i).coeff n‖ ≤ A) (n : ℕ) :
    ‖(∏ i, (P i)^(t i)).coeff n‖ ≤ A^(∑ i, t i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact cm_mark_shear_norm_one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact cm_mark_shear_norm_mul _ _ (pow_nonneg hA _) (pow_nonneg hA _)
      (cm_mark_shear_norm_pow _ _ hA (hP i)) ih n

end Q484.Signed
