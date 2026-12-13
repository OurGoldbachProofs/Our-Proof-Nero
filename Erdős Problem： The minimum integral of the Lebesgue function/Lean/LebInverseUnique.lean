import Mathlib
open scoped Real
namespace Leb

theorem fourier_eq_of_all {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f (2 * π)) (pg : Function.Periodic g (2 * π))
    (eq : ∀ k : ℤ, (∫ x : ℝ in (-π)..π, Complex.exp (-(k : ℂ)*x*Complex.I)*f x) =
      ∫ x : ℝ in (-π)..π, Complex.exp (-(k : ℂ)*x*Complex.I)*g x) : f = g := by
  let : Fact (0 < 2 * π) := ⟨by positivity⟩
  have periodic : Function.Periodic (fun x => f x - g x) (2 * π) :=
    fun x => by simp only [pf x, pg x]
  let F : C(AddCircle (2 * π), ℂ) := ⟨periodic.lift, by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact cf.sub cg⟩
  have eval (x : ℝ) : F x = f x - g x := rfl
  have zero : fourierCoeff F = 0 := by
    funext k
    rw [fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring]
    have factor (x : ℝ) : fourier (-k) (x : AddCircle (2 * π)) =
        Complex.exp (-(k : ℂ)*x*Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    simp_rw [factor, eval, smul_eq_mul, mul_sub]
    have c : Continuous (fun x : ℝ => Complex.exp (-(k : ℂ)*x*Complex.I)) := by fun_prop
    rw [intervalIntegral.integral_sub, eq k, sub_self, smul_zero, Pi.zero_apply]
    · exact (c.mul cf).intervalIntegrable _ _
    · exact (c.mul cg).intervalIntegrable _ _
  have hs := hasSum_fourier_series_of_summable (f := F)
    (by rw [zero]; exact summable_zero)
  have hz : F = 0 := by
    simp only [zero, Pi.zero_apply, zero_smul] at hs
    exact hs.unique hasSum_zero
  funext x
  apply sub_eq_zero.mp
  rw [← eval, hz]
  rfl
#print axioms fourier_eq_of_all
end Leb
