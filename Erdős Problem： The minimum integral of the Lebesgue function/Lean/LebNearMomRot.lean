import LebNearMomPoly
import LebNearBase
import LebReflectCircle
open Complex Finset
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}
theorem mom_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis,add_mul,exp_add]
theorem mom_ne (x : ℝ) : cis x ≠ 0 := exp_ne_zero _
theorem mom_cancel (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [← mom_add,neg_add_cancel]; simp [cis]
theorem mom_expand (x : Fin n → ℝ) (t : ℝ) (z : ℂ) :
    F x (cis (-t) * z) = cis (-2*n*t) *
      ∏ i, (z - cis t * cis (phi x i)) := by
  have he : cis (-2*n*t) = ∏ _ : Fin n × Bool, cis (-t) := by
    rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      cis,cis,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he,← prod_mul_distrib,F]
  apply prod_congr rfl
  intro i _
  rw [mul_sub,← mul_assoc,mom_cancel,one_mul]

theorem mom_fraction (hu : Function.Injective (fun i => cis (phi x i))) (t s : ℝ) (hs : |s| < 1) :
    G x t s = cis (-2*n*t) +
      ∑ i, F x (cis (phi x i + -t)) /
      ((cis (t/2) * s - cis (phi x i)) * (Fpoly x).derivative.eval (cis (phi x i))) := by
  have hz : ∀ i, cis (t/2) * s ≠ cis (phi x i) := by
    intro i e
    have h := congrArg norm e
    simp only [norm_mul,cis,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  unfold G
  rw [show cis (-(t/2)) * (s:ℂ) = cis (-t) * (cis (t/2) * s) by
    rw [← mul_assoc,← mom_add]; congr 2; ring]
  rw [mom_expand, mul_div_assoc]
  unfold F
  rw [ratioFraction hu (fun i => cis t * cis (phi x i)) _ hz,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc,Fpoly_deriv_prod,← mom_expand, mom_add,mul_comm (cis (phi x i))]
  rfl
end Leb
