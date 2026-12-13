import Mathlib
open Real MeasureTheory Filter
open scoped Real
namespace Leb
theorem reflected_integrals {f b : ℝ → ℝ}
    (hf : Measurable f) (hp : Function.Periodic f (2*π))
    (pos : ∀ t, 0 ≤ f t)
    (hb : IntervalIntegrable b volume (-π) π)
    (eq : ∀ t, 2 * b t = f t + f (-t)) (s : ℝ) :
    IntervalIntegrable (fun t => f (s+t)) volume (-π) π ∧
    (∫ t in (-π)..π, f (s+t)) = ∫ t in (-π)..π, b t := by
  have hb2 : IntervalIntegrable (fun t => 2 * b t) volume (-π) π := hb.const_mul 2
  have h1 : IntervalIntegrable f volume (-π) π := by
    apply hb2.mono_fun' hf.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs,abs_of_nonneg (pos t),eq]
      exact le_add_of_nonneg_right (pos (-t))
  have h2 : IntervalIntegrable (fun t => f (-t)) volume (-π) π := by
    apply hb2.mono_fun' (hf.comp measurable_neg).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (pos (-t)),eq]
      exact le_add_of_nonneg_left (pos t)
  have e : (-π + 2*π) = π := by ring
  constructor
  · have h := (hp.intervalIntegrable (by positivity) (t := -π) (by rwa [e]) (s + -π) (s + π)).comp_add_left s
    simpa only [add_sub_cancel_left] using h
  rw [intervalIntegral.integral_comp_add_left]
  have shift := hp.intervalIntegral_add_eq (s + -π) (-π)
  rw [show s + -π + 2 * π = s + π by ring,e] at shift
  rw [shift]
  have u : (∫ t in (-π)..π, 2 * b t) = ∫ t in (-π)..π, f t + f (-t) :=
    intervalIntegral.integral_congr (fun t _ => eq t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_comp_neg,neg_neg] at u
  linarith
end Leb
