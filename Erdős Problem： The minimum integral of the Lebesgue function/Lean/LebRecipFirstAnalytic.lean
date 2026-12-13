import Mathlib

open Complex Real
namespace Leb

theorem poisson_kernel_angle {r : ℝ} (hr : 0 < r) (θ s : ℝ) :
    poissonKernel 0 (r * Complex.exp (θ * I)) (Complex.exp (s * I)) =
      (1-r^2)/(1-2*r*Real.cos (θ-s)+r^2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, ← normSq_eq_norm_sq (_ - _),
    normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq]
  simp only [norm_exp_ofReal_mul_I, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_one, one_pow, mul_re, conj_re, conj_im,
    ofReal_re, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub]
  ring

theorem poisson_eval {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) (P : Polynomial ℂ) :
    (∫ s in -Real.pi..Real.pi,
      (((1-r^2)/(1-2*r*Real.cos (θ-s)+r^2):ℝ):ℂ) * P.eval (Complex.exp (s * Complex.I))) =
      2 * Real.pi * P.eval (r * Complex.exp (θ * Complex.I)) := by
  have hw : (r : ℂ) * Complex.exp (θ * I) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, abs_of_pos hr] using hr1
  have h := P.differentiable.diffContOnCl.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right
      (fun t ↦ (poissonKernel 0 (r * Complex.exp (θ * I)) • (fun z ↦ P.eval z)) (circleMap 0 1 t)),
    zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
    inv_smul_eq_iff₀ (by positivity)] at h
  change (∫ s in -Real.pi..Real.pi, poissonKernel 0 (r * Complex.exp (θ * I)) (circleMap 0 1 s) • P.eval (circleMap 0 1 s)) = (2 * Real.pi) • P.eval (r * Complex.exp (θ * I)) at h
  simpa only [ circleMap_zero, Complex.ofReal_one, one_mul,
    poisson_kernel_angle hr, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

#print axioms poisson_eval
end Leb
