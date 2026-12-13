import Mathlib
open Complex
open scoped Real
namespace Leb

theorem horizontal_shift {f : ℂ → ℂ} {h : ℝ}
    (per : Function.Periodic f (2 * (Real.pi : ℂ)))
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    (y : ℝ) (hy : |y| ≤ h) :
    (∫ x : ℝ in (-π)..π, f x) = ∫ x : ℝ in (-π)..π, f (x + y * I) := by
  have edge (t : ℝ) : f ((π : ℂ) + t * I) = f (((-π : ℝ) : ℂ) + t * I) := by
    convert per (((-π : ℝ) : ℂ) + t * I) using 2
    push_cast
    ring
  have rect := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-π, 0⟩ ⟨π, y⟩
    (by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply hd
      have hm : z.im ∈ Set.uIcc (0 : ℝ) y := hz.2
      rcases Set.mem_uIcc.mp hm with hm|hm
      · exact (abs_le.mpr ⟨by linarith [abs_nonneg y], hm.2.trans (le_abs_self _)⟩).trans hy
      · exact (abs_le.mpr ⟨(neg_abs_le y).trans hm.1, hm.2.trans (abs_nonneg _)⟩).trans hy)
  change (_ - _ + I • (∫ t : ℝ in (0 : ℝ)..y, f ((π : ℂ) + t * I)) -
    I • (∫ t : ℝ in (0 : ℝ)..y, f (((-π : ℝ) : ℂ) + t * I))) = 0 at rect
  simpa only [edge, add_sub_cancel_right, ofReal_zero, zero_mul, add_zero, sub_eq_zero] using rect

theorem contour_shift {f : ℂ → ℂ} {h : ℝ}
    (per : Function.Periodic f (2 * (Real.pi : ℂ)))
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    (k : ℤ) (y : ℝ) (hy : |y| ≤ h) :
    (∫ x : ℝ in (-π)..π, exp (-(k : ℂ) * x * I) * f (x + y * I)) =
      exp (-(k : ℂ) * y) * (∫ x : ℝ in (-π)..π, exp (-(k : ℂ) * x * I) * f x) := by
  have periodic : Function.Periodic (fun z : ℂ => exp (-(k : ℂ) * z * I) * f z)
      (2 * (Real.pi : ℂ)) := by
    intro z
    dsimp only
    rw [per z, show -(k : ℂ) * (z + 2 * (π : ℂ)) * I =
      -(k : ℂ) * z * I + ((-k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have diff : ∀ z : ℂ, |z.im| ≤ h →
      DifferentiableAt ℂ (fun w : ℂ => exp (-(k : ℂ) * w * I) * f w) z := by
    intro z hz
    apply DifferentiableAt.mul _ (hd z hz)
    fun_prop
  rw [horizontal_shift periodic diff y hy, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← mul_assoc, ← exp_add]
  congr 2
  linear_combination (k : ℂ) * (y : ℂ) * Complex.I_sq
#print axioms contour_shift
end Leb
