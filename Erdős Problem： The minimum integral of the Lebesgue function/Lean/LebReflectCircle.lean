import LebBase
open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace Leb
variable {n : ℕ}
def Fpoly (x : Fin n → ℝ) : Polynomial ℂ := ∏ j : Fin n × Bool, (X - C (cis (phi x j)))
theorem Fpoly_eval (x : Fin n → ℝ) (z : ℂ) : (Fpoly x).eval z = F x z := by
  simp [Fpoly,F,Polynomial.eval_prod]
theorem Fpoly_degree (x : Fin n → ℝ) : (Fpoly x).natDegree = 2*n := by
  rw [Fpoly,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [Nat.mul_comm]
theorem F_ne (x : Fin n → ℝ) {z : ℂ} (hz : ‖z‖ < 1) : F x z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  intro e
  rw [e] at hz
  simp [cis] at hz
theorem F_quad (x : Fin n → ℝ) (z : ℂ) :
    F x z = ∏ j, (z^2 - 2 * ↑(Real.cos (Real.arccos (x j))) * z + 1) := by
  unfold F
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fintype.prod_bool,phi,ite_true,Bool.false_eq_true,ite_false,cis,ofReal_neg,neg_mul,
    ofReal_cos,Complex.cos,exp_neg]
  have hn := Complex.exp_ne_zero ((Real.arccos (x j) : ℂ) * I)
  field_simp
  <;> ring
theorem F_zero (x : Fin n → ℝ) : F x 0 = 1 := by simp [F_quad]
theorem F_conj (x : Fin n → ℝ) (z : ℂ) : F x (conj z) = conj (F x z) := by
  simp only [F_quad,map_prod,map_add,map_sub,map_pow,map_mul,conj_ofReal,map_one,map_ofNat]
theorem F_inv (x : Fin n → ℝ) {z : ℂ} (hz : z ≠ 0) : F x z = z^(2*n) * F x z⁻¹ := by
  rw [F_quad,F_quad,pow_mul,show (z^2)^n = ∏ _ : Fin n, z^2 by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  field_simp
  <;> ring
theorem Fpoly_deriv_prod (x : Fin n → ℝ) (i : Fin n × Bool) :
    (Fpoly x).derivative.eval (cis (phi x i)) =
      ∏ j ∈ Finset.univ.erase i, (cis (phi x i) - cis (phi x j)) := by
  rw [Fpoly,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Polynomial.derivative_mul]
  simp [Polynomial.eval_prod]
#print axioms Fpoly_deriv_prod
end Leb
