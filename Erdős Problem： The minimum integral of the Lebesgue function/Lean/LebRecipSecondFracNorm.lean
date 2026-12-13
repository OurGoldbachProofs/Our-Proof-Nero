import LebRecipSecondFracAux
open Complex
namespace Leb
lemma frac_norm (t a b : ℝ) (d : ℂ) (hder : 2 * cis a * ↑b = I * cis t * d) :
    ‖(1 - cis t ^2) / (-cis t * d)‖ = |Real.sin t| / |b| := by
  have h := congrArg (fun z : ℂ => ‖z‖) hder
  have u : ∀ t : ℝ, ‖cis t‖ = 1 := fun t => norm_exp_ofReal_mul_I _
  simp only [norm_mul,u,norm_I,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat] at h
  rw [norm_div,frac_unit,norm_mul,norm_neg,u,one_mul,← h]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
end Leb
