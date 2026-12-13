import Mathlib
open Complex MeasureTheory
open scoped Real
namespace Leb

theorem mode_swap {P : ℝ → ℝ} {F : ℝ → ℂ} (hp : Continuous P) (hf : Continuous F)
    (k : ℤ) (c : ℂ)
    (he : ∀ t : ℝ, (∫ x : ℝ in (-π)..π, exp (-(k:ℂ)*x*I) * (P (x-t) : ℂ)) =
      2 * (π:ℂ) * c * exp (-(k:ℂ)*t*I)) :
    (∫ x : ℝ in (-π)..π, exp (-(k:ℂ)*x*I) *
      ((1 / (2*π) : ℝ) • ∫ t : ℝ in (-π)..π, P (x-t) • F t)) =
    c * (∫ x : ℝ in (-π)..π, exp (-(k:ℂ)*x*I) * F x) := by
  let g := fun x t : ℝ => exp (-(k:ℂ)*x*I) * (P (x-t) : ℂ) * F t
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  have swap : (∫ x : ℝ in (-π)..π, ∫ t : ℝ in (-π)..π, g x t) =
      ∫ t : ℝ in (-π)..π, ∫ x : ℝ in (-π)..π, g x t := by
    simp only [intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (hg.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := -π) (b := π)).prod (isCompact_Icc (a := -π) (b := π))))
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  trans ((1 / (2*π) : ℝ) : ℂ) * (∫ x : ℝ in (-π)..π, ∫ t : ℝ in (-π)..π, g x t)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [real_smul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [swap, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [g]
  rw [intervalIntegral.integral_mul_const, he]
  push_cast
  have nz : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem mode_inverse (k : ℤ) (h : ℝ) :
    exp (-((k.natAbs:ℕ):ℂ)*h) *
      (exp (-(k:ℂ)*h) + exp (-(k:ℂ)*(-h:ℝ)) - exp (-((k.natAbs:ℕ):ℂ)*h)) = 1 := by
  rcases le_total 0 k with hk|hk
  · have e : ((k.natAbs:ℕ):ℂ) = (k:ℂ) := by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun i : ℤ => (i:ℂ)) (show (k.natAbs:ℤ) = k by omega)
    rw [e, add_sub_cancel_left, ← exp_add, ofReal_neg]
    ring_nf
    exact exp_zero
  · have e : ((k.natAbs:ℕ):ℂ) = -(k:ℂ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun i : ℤ => (i:ℂ)) (show (k.natAbs:ℤ) = -k by omega)
    rw [e, ofReal_neg, show -(k:ℂ) * -(h:ℂ) = - -(k:ℂ) * h by ring,
      add_sub_cancel_right, ← exp_add]
    ring_nf
    exact exp_zero

#print axioms mode_swap
#print axioms mode_inverse
end Leb
