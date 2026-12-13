import LebInverseCommute
open Real MeasureTheory
open scoped Real
noncomputable section
namespace Leb

theorem continuous_inverseStep_param {X : Type*} [TopologicalSpace X] {d : ℝ} (hd : 0 < d)
    {f : X → ℂ → ℂ} {x : X → ℝ}
    (hf : ∀ y : ℝ, |y| ≤ d →
      Continuous (fun p : X × ℝ => f p.1 (p.2 + y * Complex.I))) (hx : Continuous x) :
    Continuous (fun p => inverseStep d (f p) (x p)) := by
  have hp : Continuous (fun p => f p (x p + d * Complex.I)) :=
    (hf d (abs_of_pos hd).le).comp (continuous_id.prodMk hx)
  have hm : Continuous (fun p => f p (x p - d * Complex.I)) := by
    have hm := (hf (-d) (by simp [abs_of_pos hd])).comp (continuous_id.prodMk hx)
    simpa only [Function.comp_def, id_eq, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hm
  have hz : Continuous (Function.uncurry (fun a (s : ℝ) => f a s)) := by
    change Continuous (fun p : X × ℝ => f p.1 p.2)
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hf 0 (by simpa using hd.le)
  exact (hp.add hm).sub (continuous_smoothC_param (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)) hz hx)

theorem continuous_inversePair {d : ℝ} (hd : 0 < d) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) {p : ℂ × ℂ | |p.1.im| ≤ d ∧ |p.2.im| ≤ d}) :
    Continuous (Function.uncurry (inversePair d f)) := by
  apply continuous_inverseStep_param hd
    (f := fun p : ℝ × ℝ => fun z => inverseStep d (f z) p.2) (x := Prod.fst) _ continuous_fst
  intro y hy
  apply continuous_inverseStep_param hd
    (f := fun p : (ℝ × ℝ) × ℝ => f (p.2 + y * Complex.I))
    (x := fun p => p.1.2) _ continuous_fst.snd
  intro w hw
  apply hf.comp_continuous (f := fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
    ((p.1.2 : ℂ) + y * Complex.I, (p.2 : ℂ) + w * Complex.I)) (by fun_prop)
  intro p
  simpa using And.intro hy hw
#print axioms continuous_inversePair
end Leb
