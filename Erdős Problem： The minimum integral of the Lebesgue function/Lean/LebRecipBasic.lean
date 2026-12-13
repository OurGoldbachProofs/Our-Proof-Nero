import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {ρ : ℝ} {n : ℕ}

theorem poisson_denom (hr : 0 < ρ) (ht : ρ < 1) (t : ℝ) :
    0 < 1-2*ρ*cos t+ρ^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr.le,sq_pos_of_pos (sub_pos.mpr ht)]

theorem continuous_poisson (hr : 0 < ρ) (ht : ρ < 1) : Continuous (poisson ρ) := by
  have hc : Continuous (fun t => 1-2*ρ*Real.cos t+ρ^2) := by fun_prop
  exact continuous_const.div hc fun t => (poisson_denom hr ht t).ne'

theorem poisson_nonneg (hr : 0 < ρ) (ht : ρ < 1) (t : ℝ) : 0 ≤ poisson ρ t :=
  div_nonneg (by nlinarith) (poisson_denom hr ht t).le

theorem poisson_upper (hr : 0 < ρ) (ht : ρ < 1) (t : ℝ) :
    poisson ρ t ≤ 2/(1-ρ) := by
  rw [poisson, div_le_div_iff₀ (poisson_denom hr ht t) (sub_pos.mpr ht)]
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one t) hr.le,
    mul_nonneg (sq_nonneg (1-ρ)) (sub_pos.mpr ht).le]

theorem continuous_smooth (hr : 0 < ρ) (ht : ρ < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (smooth ρ f) := by
  have hp := continuous_poisson hr ht
  unfold smooth
  apply continuous_const.mul
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s : ℝ => poisson ρ (t-s)*f s) (by unfold Function.uncurry; fun_prop) _ _

theorem density_cont (x : Fin n → ℝ) : Continuous (density x) := by
  unfold density p nodal
  fun_prop

theorem smoothA_nonneg (x : Fin n → ℝ) (hr : 0 < r n) (ht : r n < 1) (θ : ℝ) :
    0 ≤ smoothA x θ := by
  apply mul_nonneg (by positivity : (0:ℝ) ≤ 1/(2*π))
  exact intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun t _ =>
    mul_nonneg (poisson_nonneg hr ht _) (abs_nonneg _)

theorem smoothB_nonneg (x : Fin n → ℝ) (hr : 0 < r n) (ht : r n < 1) (θ : ℝ) :
    0 ≤ smoothB x θ := by
  unfold smoothB
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (poisson_nonneg hr ht _) (by unfold atom w; positivity)

theorem continuous_smoothA (x : Fin n → ℝ) (hr : 0 < r n) (ht : r n < 1) :
    Continuous (smoothA x) := continuous_smooth hr ht (density_cont x)

theorem continuous_smoothB (x : Fin n → ℝ) (hr : 0 < r n) (ht : r n < 1) :
    Continuous (smoothB x) := by
  have hp := continuous_poisson hr ht
  unfold smoothB
  fun_prop
#print axioms continuous_smooth
end Leb
