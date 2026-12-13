import LebInverseOne
import LebInverseJoint
import LebInverseSymm
open Complex
namespace Leb

private theorem cslice {ρ : ℝ} (hr : 0 < ρ) (ht : ρ < 1)
    (g : ℝ → ℝ → ℂ) (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (fun s => smoothC ρ (fun u => g u s) t) := by
  have c := (continuous_smoothC_left hr ht (f := g) hg).comp
    (show Continuous (fun s : ℝ => (t,s)) from continuous_const.prodMk continuous_id)
  exact c

private theorem row_continuous (g : ℝ → ℝ → ℂ) (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (g t) := hg.comp (show Continuous (fun s : ℝ => (t,s)) from continuous_const.prodMk continuous_id)

set_option maxHeartbeats 600000 in
theorem smooth_inversePair {d : ℝ} (hd : 0 < d) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) {p : ℂ × ℂ | |p.1.im| ≤ d ∧ |p.2.im| ≤ d})
    (symm : ∀ t s, f t s = f s t)
    (per : ∀ z, Function.Periodic (f z) (2 * (Real.pi : ℂ)))
    (diff : ∀ z : ℂ, |z.im| ≤ d → ∀ w : ℂ, |w.im| ≤ d → DifferentiableAt ℂ (f z) w)
    (x y : ℝ) :
    smooth (Real.exp (-d)) (fun t => smooth (Real.exp (-d))
      (fun s => (inversePair d f t s).re) y) x = (f x y).re := by
  have hr := Real.exp_pos (-d)
  have ht := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have line : ∀ z : ℂ, |z.im| ≤ d → Continuous (inverseStep d (f z)) := by
    intro z hz
    apply continuous_inverseStep_param hd (f := fun _ : ℝ => f z) (x := id) _ continuous_id
    intro w hw
    exact hf.comp_continuous (f := fun p : ℝ × ℝ => (z, (p.2 : ℂ) + w * I))
      (by fun_prop) (by intro p; simp [hz,hw])
  have joint : Continuous (Function.uncurry (fun t : ℝ => inverseStep d (f t))) := by
    apply continuous_inverseStep_param hd (f := fun p : ℝ × ℝ => f p.1) (x := Prod.snd)
      _ continuous_snd
    intro w hw
    exact hf.comp_continuous (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.1 : ℂ), (p.2 : ℂ) + w * I))
      (by fun_prop) (by intro p; simp [hd.le,hw])
  have inner : ∀ t : ℝ, smoothC (Real.exp (-d)) (inversePair d f t) y = inverseStep d (f y) t := by
    intro t
    have hp : |((t : ℂ) + d*I).im| ≤ d := by simp [abs_of_pos hd]
    have hm : |((t : ℂ) - d*I).im| ≤ d := by simp [abs_of_pos hd]
    have cont := cslice hr ht (fun u : ℝ => inverseStep d (f u)) joint t
    change smoothC (Real.exp (-d)) (fun s => inverseStep d (f (t + d*I)) s + inverseStep d (f (t - d*I)) s -
      smoothC (Real.exp (-d)) (fun u : ℝ => inverseStep d (f u) s) t) y = _
    rw [smoothC_sub hr ht (f := fun s => inverseStep d (f (t+d*I)) s + inverseStep d (f (t-d*I)) s)
      ((line _ hp).add (line _ hm)) cont, smoothC_add hr ht (line _ hp) (line _ hm),
      smoothC_inverseStep hd (per _) (diff _ hp), smoothC_inverseStep hd (per _) (diff _ hm),
      ← smoothC_swap hr ht (f := fun u : ℝ => inverseStep d (f u)) joint t y]
    have eq : (fun u : ℝ => smoothC (Real.exp (-d)) (inverseStep d (f u)) y) =
        (fun u : ℝ => f y u) := by
      funext u
      rw [smoothC_inverseStep hd (per _) (diff _ (by simp [hd.le])), symm]
    rw [eq, symm (t+d*I), symm (t-d*I)]
    rfl
  have row : (fun t => smooth (Real.exp (-d)) (fun s => (inversePair d f t s).re) y) =
      (fun t => (inverseStep d (f y) t).re) := by
    funext t
    have hc : Continuous (inversePair d f t) :=
      row_continuous (inversePair d f) (continuous_inversePair hd hf) t
    rw [← smoothC_re hr ht hc, inner t]
  have hy : |(y : ℂ).im| ≤ d := by simp [hd.le]
  rw [row, ← smoothC_re hr ht (line _ hy), smoothC_inverseStep hd (per _) (diff _ hy), symm]
#print axioms smooth_inversePair
end Leb
