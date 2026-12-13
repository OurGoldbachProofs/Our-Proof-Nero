import LebBase
import LebRecipFirstAnalytic
open Real MeasureTheory Filter
open scoped Real Topology
namespace Leb
set_option maxHeartbeats 1000000
theorem inv_delta_sq_tendsto (M : ℝ) :
    Tendsto (fun n : ℕ => M * h n * Real.log n) atTop (𝓝 0) := by
  have q : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have r := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul 2
    rw [mul_zero] at r
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg hx) (by linarith)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have p : 0 < x := by linarith
      have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
      rw [Real.log_sqrt p.le] at H
      change Real.log x / x ≤ 2 * (Real.sqrt x)⁻¹
      rw [div_le_iff₀ p, mul_assoc, inv_mul_eq_div, Real.div_sqrt]
      linarith
  have u := ((t.comp q).pow 2).const_mul (40 * M)
  simp only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), mul_zero] at u
  apply u.congr'
  filter_upwards with n
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.log_sqrt (Nat.cast_nonneg n)]
  unfold h
  ring

theorem inv_smooth_bound {ρ : ℝ} (hr : 0 < ρ) (hs : ρ < 1)
    (hc : Continuous (poisson ρ)) {f : ℝ → ℝ} (hf : Continuous f)
    (per : Function.Periodic f (2*π)) (t c : ℝ)
    (diff : ∀ s, |f (t-s)-f t| ≤ |s| * c) :
    |smooth ρ f t - f t| ≤ 1/(2*π) * ((∫ s in -π..π, poisson ρ s * |s|) * c) := by
  have norm : (∫ s in -π..π, poisson ρ s) = 2*π := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simpa [poisson] using poisson_eval hr hs 0 1
  let F := fun s => poisson ρ s * f (t-s)
  have period : Function.Periodic F (2*π) := by
    intro s
    simp [F,poisson,show t-(s+2*π) = t-s-2*π by ring,per.sub_eq]
  have center : smooth ρ f t = 1/(2*π) * ∫ s in -π..π, poisson ρ s * f (t-s) := by
    unfold smooth
    apply congrArg (fun z : ℝ => 1/(2*π)*z)
    have id : (fun s => poisson ρ (t-s)*f s) = fun s => F (t-s) := by
      ext s; simp [F]
    rw [id,intervalIntegral.integral_comp_sub_left]
    have e := period.intervalIntegral_add_eq (t-π) (-π)
    rw [show t-π+2*π=t - -π by ring, show -π+2*π = π by ring] at e
    exact e
  have eq : smooth ρ f t - f t = 1/(2*π) * ∫ s in -π..π, poisson ρ s * (f (t-s) - f t) := by
    simp_rw [mul_sub]
    rw [center,intervalIntegral.integral_sub,intervalIntegral.integral_mul_const,norm]
    · field_simp
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [eq,abs_mul,abs_of_pos (show 0 < 1/(2*π) by positivity),← intervalIntegral.integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : -π ≤ π := by linarith [pi_pos]
  refine (intervalIntegral.abs_integral_le_integral_abs hp).trans ?_
  apply intervalIntegral.integral_mono_on hp
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro s _
  have pos : 0 ≤ poisson ρ s := by
    unfold poisson
    exact div_nonneg (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one s) hr.le,sq_nonneg (1-ρ)])
  rw [abs_mul, abs_of_nonneg pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (diff s) pos
#print axioms inv_smooth_bound
end Leb
