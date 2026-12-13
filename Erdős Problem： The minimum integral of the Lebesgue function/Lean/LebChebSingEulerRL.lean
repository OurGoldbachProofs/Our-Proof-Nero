import Mathlib

open MeasureTheory Filter Topology
open scoped FourierTransform
namespace Leb

theorem euler_cos_limit (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos ((2*n:ℝ)*t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) / Real.pi) atTop (cocompact ℝ) :=
    (Tendsto.atTop_div_const Real.pi_pos tendsto_natCast_atTop_atTop).mono_right atTop_le_cocompact
  have h := (Complex.continuous_re.tendsto 0).comp
    ((Real.zero_at_infty_fourier ((Set.Icc 0 Real.pi).indicator (fun t => (f t : ℂ)))).comp ht)
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  let e : ℝ → ℂ := fun t => Complex.exp (↑(-2 * Real.pi * t * ((n : ℝ) / Real.pi)) * Complex.I)
  have hc : ContinuousOn (fun t => e t * (f t : ℂ)) (Set.Icc 0 Real.pi) := by
    unfold e
    fun_prop
  have he : (fun t => e t * (Set.Icc 0 Real.pi).indicator (fun t => (f t : ℂ)) t) =
      (Set.Icc 0 Real.pi).indicator (fun t => e t * (f t : ℂ)) := by
    funext t
    exact (Set.indicator_mul_right _ e (fun t => (f t : ℂ))).symm
  change (∫ t, e t * (Set.Icc 0 Real.pi).indicator (fun t => (f t : ℂ)) t).re = _
  rw [he, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le Real.pi_pos.le,
    ← integral_Icc_eq_integral_Ioc]
  refine (integral_re (μ := volume.restrict (Set.Icc 0 Real.pi)) hc.integrableOn_Icc).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  change (e t * (f t : ℂ)).re = _
  have angle : -2 * Real.pi * t * ((n : ℝ) / Real.pi) = -(2 * (n : ℝ) * t) := by
    field_simp [Real.pi_ne_zero]
  unfold e
  rw [angle, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

#print axioms euler_cos_limit
end Leb
