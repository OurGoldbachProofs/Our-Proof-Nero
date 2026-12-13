import LebInverseCommute
import LebRecipBasic
open Real MeasureTheory
open scoped Real
namespace Leb
theorem smooth_error {f : ℝ → ℂ} {k : ℝ → ℝ} {ρ ε : ℝ} (hr : 0<ρ) (ht : ρ<1)
    (hf : Continuous f) (hk : Continuous k) (bnd : ∀ x, |(f x).re - k x| ≤ ε * k x) (t : ℝ) :
    |(smoothC ρ f t).re - smooth ρ k t| ≤ ε * smooth ρ k t := by
  rw [smoothC_re hr ht hf, smooth, smooth, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * π))]
  rw [mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : Continuous (fun s => poisson ρ (t-s)) :=
    (continuous_poisson hr ht).comp (continuous_const.sub continuous_id)
  have x : IntervalIntegrable (fun s => poisson ρ (t-s) * (f s).re) volume (-π) π := (hp.mul (Complex.continuous_re.comp hf)).intervalIntegrable (-π) π (μ := volume)
  have y : IntervalIntegrable (fun s => poisson ρ (t-s) * k s) volume (-π) π := (hp.mul hk).intervalIntegrable (-π) π (μ := volume)
  rw [← intervalIntegral.integral_sub x y, ← intervalIntegral.integral_const_mul]
  have p : -π ≤ π := by linarith [pi_pos]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs p)
  apply intervalIntegral.integral_mono_on p (x.sub y).abs (y.const_mul ε)
  intro s _
  simp only [Function.comp_apply, ← mul_sub, abs_mul, abs_of_nonneg (poisson_nonneg hr ht _)]
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (bnd s) (poisson_nonneg hr ht _)
#print axioms smooth_error
end Leb
