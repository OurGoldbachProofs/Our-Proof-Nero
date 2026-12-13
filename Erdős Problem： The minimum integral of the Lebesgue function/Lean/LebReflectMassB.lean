import LebReflectNodal
import LebReflectMassA
open Real Polynomial Polynomial.Chebyshev
open scoped Real
namespace Leb
variable {n : ℕ}
theorem massB_lower (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : Interior x) : 1 ≤ massB x := by
  let P := T ℝ ((n-1:ℕ) : ℤ)
  have deg : (↑(Finset.univ : Finset (Fin n)).card : WithBot ℕ) = P.degree + 1 := by
    simp only [P,degree_T, Int.natAbs_natCast, Finset.card_univ,Fintype.card_fin]
    norm_cast
    omega
  have sum := Lagrange.leadingCoeff_eq_sum (s := Finset.univ) hx.1.injOn deg
  have bound : ∀ i, |P.eval (x i)| ≤ 1 := by
    intro i
    have he := Real.cos_arccos (hx.2 i).1.le (hx.2 i).2.le
    rw [← he,T_real_cos]
    exact abs_cos_le_one _
  have pos : 0 < (2:ℝ)^(n-1) := by positivity
  have eq : (2:ℝ)^(n-1) = 2 * P.leadingCoeff := by
    rw [show P = T ℝ ((n-1:ℕ):ℤ) from rfl,leadingCoeff_T,Int.natAbs_natCast,mul_comm,← pow_succ]
    congr 1; omega
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  nth_rw 1 [eq]
  rw [sum,Finset.mul_sum,massB,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Fintype.sum_bool,atom_eq hx,nodal_deriv,abs_mul,abs_of_pos pos]
  have h : P.eval (x i) / (∏ j ∈ Finset.univ.erase i, (x i - x j)) ≤ 1 / |∏ j ∈ Finset.univ.erase i, (x i - x j)| := (le_abs_self (P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j))).trans
    (by rw [abs_div]; exact div_le_div_of_nonneg_right (bound i) (abs_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [← two_mul, mul_left_comm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  exact le_rfl
#print axioms massB_lower
end Leb
