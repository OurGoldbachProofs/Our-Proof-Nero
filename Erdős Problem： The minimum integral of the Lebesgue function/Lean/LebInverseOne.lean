import LebInverseCommute
import LebInversePoissonMode
import LebInverseStepMode
import LebInverseUnique
open Complex MeasureTheory
open scoped Real
namespace Leb

theorem periodic_smoothC (ρ : ℝ) (f : ℝ → ℂ) : Function.Periodic (smoothC ρ f) (2*π) := by
  intro x
  unfold smoothC
  have eq : (fun t => poisson ρ (x + 2*π - t)) = (fun t => poisson ρ (x-t)) := by
    funext t
    simp only [poisson, show x + 2*π - t = x - t + 2*π by ring, Real.cos_add_two_pi]
  simp_rw [show ∀ t, poisson ρ (x+2*π-t) = poisson ρ (x-t) from congrFun eq]

theorem inverseStep_of_mode {f : ℂ → ℂ} {h : ℝ}
    (hh : 0 < h) (per : Function.Periodic f (2 * (Real.pi : ℂ)))
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    (cs : ∀ u : ℝ → ℂ, Continuous u → Continuous (smoothC (Real.exp (-h)) u))
    (pm : ∀ (k : ℤ) (t : ℝ),
      (∫ x : ℝ in (-π)..π, exp (-(k : ℂ)*x*I) * (poisson (Real.exp (-h)) (x-t) : ℂ)) =
        2 * (π : ℂ) * exp (-((k.natAbs:ℕ):ℂ)*h) * exp (-(k:ℂ)*t*I))
    (t : ℝ) : smoothC (Real.exp (-h)) (inverseStep h f) t = f t := by
  have c₀ : Continuous (fun x : ℝ => f x) := by
    simpa using strip_continuous hd (y := 0) (by simpa using hh.le)
  have c₁ := strip_continuous hd (y := h) (abs_of_pos hh).le
  have c₂ : Continuous (fun x : ℝ => f (x - h * I)) := by
    simpa only [ofReal_neg, neg_mul, sub_eq_add_neg] using
      strip_continuous hd (y := -h) (by rw [abs_neg, abs_of_pos hh])
  have ci : Continuous (inverseStep h f) := (c₁.add c₂).sub (cs _ c₀)
  have pf : Function.Periodic (fun x : ℝ => f x) (2*π) := by
    intro x
    push_cast
    exact per x
  exact congrFun (fourier_eq_of_all (cs _ ci) c₀ (periodic_smoothC _ _) pf
    (mode_step hh per hd cs pm)) t
#print axioms inverseStep_of_mode

theorem smoothC_inverseStep {f : ℂ → ℂ} {h : ℝ}
    (hh : 0 < h) (per : Function.Periodic f (2 * (Real.pi : ℂ)))
    (hd : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ f z)
    (t : ℝ) : smoothC (Real.exp (-h)) (inverseStep h f) t = f t :=
  inverseStep_of_mode hh per hd (fun _ hc => continuous_smoothC (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)) hc) (poisson_mode hh) t
#print axioms smoothC_inverseStep
end Leb
