import LebInverseAux
import LebInverseBounds
import LebInverseJoint
import LebInverseMoment
open Real
noncomputable section
namespace Leb
theorem step_error {d ε : ℝ} (hd : 0 < d) (he : 0 ≤ ε) {f : ℂ → ℂ} {k : ℝ → ℝ}
    (cf : Continuous (fun t : ℝ => f t)) (ck : Continuous k)
    (bound : ∀ z : ℂ, |z.im| ≤ d → |(f z).re - k z.re| ≤ ε * k z.re)
    (moment : ∀ t, |smooth (Real.exp (-d)) k t - k t| ≤ k t/100) (x : ℝ) :
    |(inverseStep d f x).re - k x| ≤ (4*ε+1/100)*k x := by
  rw [inverseStep, Complex.sub_re, Complex.add_re]
  apply step_error_aux _ _ _ (moment x) he
  · simpa using bound _ (shiftPlus hd x)
  · simpa using bound _ (shiftMinus hd x)
  · exact smooth_error (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
      cf ck (fun t => bound t (by simp [hd.le])) x

theorem pair_error {d δ : ℝ} (hd : 0 < d) (hp : 0 < δ) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) {p : ℂ × ℂ | |p.1.im| ≤ d ∧ |p.2.im| ≤ d})
    (bound : ∀ z w : ℂ, |z.im| ≤ d → |w.im| ≤ d →
       |(f z w).re - K δ z.re w.re| ≤ 1/100 * K δ z.re w.re)
    (moment : ∀ t s, |smooth (Real.exp (-d)) (K δ t) s - K δ t s| ≤ K δ t s/100)
    (x y : ℝ) :
    |(inversePair d f x y).re - K δ x y| ≤ K δ x y := by
  have c : Continuous (fun t : ℝ => inverseStep d (f t) y) := by
    apply continuous_inverseStep_param hd (f := fun t : ℝ => f t)
      (x := fun _ => y) _ continuous_const
    intro u hu
    apply hf.comp_continuous (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ) + u * Complex.I)) (by fun_prop)
    intro p
    simp [hd.le,hu]
  have e : ∀ z : ℂ, |z.im| ≤ d →
      |(inverseStep d (f z) y).re - K δ y z.re| ≤ (4*(1/100)+1/100) * K δ y z.re := by
    intro z hz
    rw [inverse_K_symm δ y z.re]
    refine step_error hd (by norm_num : (0:ℝ) ≤ 1/100) ?_ (inv_K_cont hp z.re)
      (fun w hw => bound z w hz hw) (moment z.re) y
    apply hf.comp_continuous (f := fun t : ℝ => (z, (t:ℂ))) (by fun_prop)
    intro t
    simp [hd.le,hz]
  rw [inverse_K_symm δ x y]
  have m := step_error hd (by norm_num) c (inv_K_cont hp y) e (moment y) x
  apply m.trans
  have nn := (abs_nonneg _).trans (moment y x)
  linarith
#print axioms pair_error
end Leb
