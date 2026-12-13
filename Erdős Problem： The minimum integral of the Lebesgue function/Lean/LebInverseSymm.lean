import LebInverseCommute

namespace Leb
open Complex
theorem inversePair_symm {d : ℝ} (hd : 0 < d) {f : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) {p : ℂ × ℂ | |p.1.im| ≤ d ∧ |p.2.im| ≤ d})
    (symm : ∀ t s, f t s = f s t) (x y : ℝ) :
    inversePair d f x y = inversePair d f y x := by
  have hr := Real.exp_pos (-d)
  have ht := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hrr : Continuous (Function.uncurry (fun t s : ℝ => f t s)) :=
    hf.comp_continuous ((continuous_ofReal.comp continuous_fst).prodMk
      (continuous_ofReal.comp continuous_snd)) (by intro p; simp [hd.le])
  have he : ∀ z : ℂ, |z.im| ≤ d → Continuous (fun t : ℝ => f t z) := by
    intro z hz
    exact hf.comp_continuous (continuous_ofReal.prodMk continuous_const)
      (by intro t; simp [hd.le,hz])
  have expand : ∀ a b : ℝ,
      smoothC (Real.exp (-d)) (fun t => inverseStep d (f t) b) a =
      (smoothC (Real.exp (-d)) (fun t => f t (b+d*I)) a +
       smoothC (Real.exp (-d)) (fun t => f t (b-d*I)) a) -
       smoothC (Real.exp (-d)) (fun t => smoothC (Real.exp (-d)) (fun u => f t u) b) a := by
    intro a b
    have h1 := he (b+d*I) (by simp [abs_of_pos hd])
    have h2 := he (b-d*I) (by simp [abs_of_pos hd])
    have h3 := continuous_smoothC_param hr ht (f := fun t s : ℝ => f t s)
      (x := fun _ => b) hrr continuous_const
    unfold inverseStep
    rw [smoothC_sub hr ht (f := fun t : ℝ => f t (b+d*I) + f t (b-d*I)) (h1.add h2) h3, smoothC_add hr ht h1 h2]
  have swap := smoothC_swap hr ht (f := fun t s : ℝ => f t s) hrr x y
  have pair : ∀ z : ℂ, (fun t : ℝ => f t z) = (fun t : ℝ => f z t) :=
    fun z => funext fun t => symm _ _
  unfold inversePair
  conv_lhs => rw [inverseStep]
  conv_rhs => rw [inverseStep]
  rw [expand x y, expand y x]
  rw [swap]
  unfold inverseStep
  rw [symm (y+d*I) (x+d*I), symm (y-d*I) (x+d*I),
    symm (y+d*I) (x-d*I), symm (y-d*I) (x-d*I)]
  rw [pair (y+d*I),pair (y-d*I),pair (x+d*I),pair (x-d*I)]
  have row : (fun s : ℝ => smoothC (Real.exp (-d)) (fun t => f t s) x) =
      (fun s : ℝ => smoothC (Real.exp (-d)) (fun t => f s t) x) := by
    funext s
    rw [pair]
  rw [row]
  abel
#print axioms inversePair_symm
end Leb
