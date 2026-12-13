import LebInverseSwap
import LebInverseContour
import LebInverseBase
open Complex MeasureTheory
open scoped Real
namespace Leb

theorem strip_continuous {f : ℂ → ℂ} {h : ℝ}
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    {y : ℝ} (hy : |y| ≤ h) : Continuous (fun x : ℝ => f (x + y * I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous (fun t : ℝ => (t : ℂ) + y * I) := by fun_prop
  exact (hd (x + y * I) (by simpa using hy)).continuousAt.comp (f := fun t : ℝ => (t : ℂ) + y * I) (x := x) hc.continuousAt

set_option maxHeartbeats 800000 in
theorem mode_step {f : ℂ → ℂ} {h : ℝ}
    (hh : 0 < h) (per : Function.Periodic f (2 * (Real.pi : ℂ)))
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    (cs : ∀ u : ℝ → ℂ, Continuous u → Continuous (smoothC (Real.exp (-h)) u))
    (pm : ∀ (k : ℤ) (t : ℝ),
      (∫ x : ℝ in (-π)..π, exp (-(k : ℂ)*x*I) * (poisson (Real.exp (-h)) (x-t) : ℂ)) =
        2 * (π : ℂ) * exp (-((k.natAbs:ℕ):ℂ)*h) * exp (-(k:ℂ)*t*I))
    (k : ℤ) :
    (∫ x : ℝ in (-π)..π, exp (-(k : ℂ)*x*I) *
      smoothC (Real.exp (-h)) (inverseStep h f) x) =
    (∫ x : ℝ in (-π)..π, exp (-(k : ℂ)*x*I) * f x) := by
  have hp : Continuous (poisson (Real.exp (-h))) := by
    have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
    have pos := Real.exp_pos (-h)
    unfold poisson
    have den : Continuous (fun t : ℝ => 1 - 2 * Real.exp (-h) * Real.cos t + Real.exp (-h)^2) := by fun_prop
    refine continuous_const.div den ?_
    intro t
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one t) pos.le
    change 1 - 2 * Real.exp (-h) * Real.cos t + Real.exp (-h)^2 ≠ 0
    have posden : 0 < 1 - 2 * Real.exp (-h) * Real.cos t + Real.exp (-h)^2 := by
      nlinarith only [this, sq_pos_of_pos (sub_pos.mpr hr)]
    exact posden.ne'
  have c₀ : Continuous (fun x : ℝ => f x) := by
    simpa using strip_continuous hd (y := 0) (by simpa using hh.le)
  have c₁ := strip_continuous hd (y := h) (abs_of_pos hh).le
  have c₂ : Continuous (fun x : ℝ => f (x - h * I)) := by
    simpa only [ofReal_neg, neg_mul, sub_eq_add_neg] using
      strip_continuous hd (y := -h) (by rw [abs_neg, abs_of_pos hh])
  have c₃ := cs _ c₀
  have ci : Continuous (inverseStep h f) := (c₁.add c₂).sub c₃
  have ce : Continuous (fun x : ℝ => exp (-(k : ℂ)*x*I)) := by fun_prop
  have shift := contour_shift per hd k (-h) (by rw [abs_neg, abs_of_pos hh])
  simp only [show ((-h : ℝ) : ℂ) * I = -((h : ℂ)*I) by rw [ofReal_neg, neg_mul], ← sub_eq_add_neg] at shift
  have neg := mode_inverse k h

  unfold smoothC
  rw [mode_swap hp ci k _ (pm k)]
  unfold inverseStep smoothC
  simp_rw [mul_sub, mul_add]
  erw [intervalIntegral.integral_sub (((ce.mul c₁).add (ce.mul c₂)).intervalIntegrable _ _)
      ((ce.mul c₃).intervalIntegrable _ _),
    intervalIntegral.integral_add ((ce.mul c₁).intervalIntegrable _ _)
      ((ce.mul c₂).intervalIntegrable _ _),
    mode_swap hp c₀ k _ (pm k), contour_shift per hd k h (abs_of_pos hh).le, shift]
  rw [← add_mul, ← sub_mul, ← mul_assoc, neg, one_mul]
#print axioms mode_step
end Leb
