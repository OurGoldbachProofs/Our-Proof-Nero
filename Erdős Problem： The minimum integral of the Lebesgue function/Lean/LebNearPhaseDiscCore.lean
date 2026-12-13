import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

private theorem unitCis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem disc_reduce {z : ℂ} (hz : ‖z‖ < 1) {b : ℝ} {y : ℂ}
    (h : ‖(1-z^2)*y‖ ≤ b/(1-‖z‖)) : ‖y‖ ≤ b/(1-‖z‖)^2 := by
  have hd := norm_sub_norm_le (1 : ℂ) (z^2)
  rw [norm_one,norm_pow] at hd
  have he : 1-‖z‖ ≤ ‖1-z^2‖ := by nlinarith [norm_nonneg z]
  rw [norm_mul] at h
  have hp := sub_pos.mpr hz
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  have hh := (le_div_iff₀ hp).mp ((mul_le_mul_of_nonneg_right he (norm_nonneg y)).trans h)
  convert hh using 1
  ring

theorem disc_backward (x : Fin n → ℝ) (z : ℂ) (hz : ‖z‖ < 1)
    (c : Fin n × Bool → ℂ) (hc : ∀ j, ‖c j‖ = atom x j)
    (hf : (1-z^2)/F x z = ∑ j,c j * (1/(1-z*cis (-phi x j)))) :
    ‖(F x z)⁻¹‖ ≤ massB x/(1-‖z‖)^2 := by
  apply disc_reduce hz
  rw [← div_eq_mul_inv,hf,massB,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul,hc,norm_div,norm_one,← mul_div_assoc,mul_one]
  have hd := norm_sub_norm_le (1 : ℂ) (z*cis (-phi x j))
  rw [norm_one,norm_mul,unitCis,mul_one] at hd
  exact div_le_div_of_nonneg_left (by rw [← hc]; exact norm_nonneg _) (sub_pos.mpr hz) hd
theorem disc_cauchy (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ (∫ t in 0..2*π, ‖f (cis t)‖)/(1-‖z‖) := by
  have hm : z ∈ Metric.ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hc := hf.differentiableOn.circleIntegral_sub_inv_smul hm
  have hi : Continuous (fun t => ‖f (cis t)‖ / (1-‖z‖)) := by
    apply Continuous.div_const
    apply Continuous.norm
    exact hf.continuous.comp (by unfold cis; fun_prop)
  have ht : ‖f z‖ ≤ ‖(2 * (π:ℂ) * Complex.I) • f z‖ := by
    rw [norm_smul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,show ‖(2:ℂ)‖ = 2 by simp,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  apply ht.trans
  rw [←hc,circleIntegral,←intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le ?_ (hi.intervalIntegrable _ _)
  filter_upwards with t
  intro _
  simp only [deriv_circleMap,circleMap_zero,Complex.ofReal_one,one_mul]
  change ‖(cis t * Complex.I) • ((cis t-z)⁻¹ • f (cis t))‖ ≤ _
  rw [norm_smul,norm_mul,unitCis,Complex.norm_I,one_mul,one_mul,norm_smul,norm_inv,
      mul_comm,← div_eq_mul_inv]
  have hd := norm_sub_norm_le (cis t) z
  rw [unitCis] at hd
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hz) hd

theorem disc_forward (x : Fin n → ℝ) (z : ℂ) (hz : ‖z‖ < 1)
    (hf : Differentiable ℂ (F x))
    (bd : ∀ t, ‖(1 - cis t ^ 2) * F x (cis t)‖ = 4 * density x t) :
    ‖F x z‖ ≤ (4 * massA x)/(1-‖z‖)^2 := by
  have hp : Function.Periodic (density x) (2*π) := by
    intro t
    simp only [density,p,Real.sin_add_two_pi,Real.cos_add_two_pi]
  have he := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π + 2*π = π by ring] at he
  apply disc_reduce hz
  apply (disc_cauchy (fun u => (1-u^2)*F x u)
    ((differentiable_const 1 |>.sub (differentiable_id.pow 2)).mul hf) z hz).trans
  simp only [bd,intervalIntegral.integral_const_mul,he,massA,le_refl]
end Leb
