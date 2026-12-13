import LebNearPhaseDiscCore
import LebReflectAngular
import LebReflectMassA
import LebReflectMassB
import LebReflectCircleDeriv
import LebRecipSecondFrac
open Real Filter
open scoped Real
noncomputable section
namespace Leb

theorem phase_disc :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
      integral x ≤ 100 * Real.log n → ∀ z : ℂ, ‖z‖ < 1 →
      ‖F x z‖ ≤ A * Real.log n / (1-‖z‖)^2 ∧
      ‖(F x z)⁻¹‖ ≤ A * Real.log n / (1-‖z‖)^2 := by
  refine ⟨3200,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro x hx hi z hz
  have hp := mass_product hn hx
  have ha : 1 ≤ massA x := by linarith [massA_lower hn hx,Real.pi_gt_three]
  have hb := massB_lower hn hx
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  constructor
  · have hf : Differentiable ℂ (F x) := by
      have e : F x = fun z => (Fpoly x).eval z := funext fun z => (Fpoly_eval x z).symm
      rw [e]
      exact (Fpoly x).differentiable
    have bd : ∀ t, ‖(1 - cis t ^ 2) * F x (cis t)‖ = 4 * density x t := by
      intro t
      rw [norm_mul,frac_unit,F_cis hx (by omega),norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp,
        show ‖cis (n*t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,Complex.norm_real,
        Real.norm_eq_abs,density,abs_mul]
      ring
    apply (disc_forward x z hz hf bd).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  · obtain ⟨c,hc,hf⟩ := fractions hx hn
    apply (disc_backward x z hz c hc (hf z (F_ne x hz))).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
#print axioms phase_disc
end Leb
