import LebInverseError
import LebInverseComplex
import LebInverseSymm
import LebInverseKernelLoss
import LebInverseKernelFormula
open Real Filter
noncomputable section
namespace Leb
set_option maxHeartbeats 1400000 in
theorem inverse_of_transform (transform : ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ t s : ℝ, smooth (r n) (fun u => smooth (r n) (fun v => (inversePair (h n) (zH (h n) (delta M n)) u v).re) s) t = H (h n) (delta M n) (a (t-s)) (a (t+s))) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
      (∀ t s, L t s = L s t) ∧ (∀ t s, 0 ≤ L t s) ∧
      (∀ t s, L t s ≤ 2*K (delta M n) t s) ∧
      (∀ t s, smooth (r n) (fun u => smooth (r n) (L u) s) t =
        H (h n) (delta M n) (a (t-s)) (a (t+s))) := by
  filter_upwards [inverse_moment,transform] with M hM hT
  filter_upwards [hM,hT] with n hn tr
  obtain ⟨hh,hδ,hd,hu,ratio,moment⟩ := hn
  have cont : ContinuousOn (Function.uncurry (zH (h n) (delta M n))) {p : ℂ × ℂ | |p.1.im| ≤ h n ∧ |p.2.im| ≤ h n} := zH_continuous hh hδ hd hu
  have symm := zH_symm (h n) (delta M n)
  have bound : ∀ t s : ℝ, |(inversePair (h n) (zH (h n) (delta M n)) t s).re -
      K (delta M n) t s| ≤ K (delta M n) t s := by
    refine pair_error hh hd cont ?_ moment
    intro z w hz hw
    have nn : 0 ≤ K (delta M n) z.re w.re :=
      (Kd_pos (a := a (z.re-w.re)) (u := a (z.re+w.re)) hd (abs_nonneg _) (abs_nonneg _)).le.trans
        (Kd_le_K hd (abs_nonneg _) (abs_nonneg _))
    have e := (Complex.abs_re_le_norm _).trans ((zH_bound hh hδ hd hu hz hw).trans
      (mul_le_mul_of_nonneg_right ratio nn))
    simpa only [Complex.sub_re, Complex.ofReal_re] using e
  refine ⟨fun t s => (inversePair (h n) (zH (h n) (delta M n)) t s).re,
    Complex.continuous_re.comp (continuous_inversePair hh cont),?_,?_,?_,?_⟩
  · exact fun t s => congrArg Complex.re (inversePair_symm hh cont symm t s)
  · intro t s
    linarith [(abs_le.mp (bound t s)).1]
  · intro t s
    linarith [(abs_le.mp (bound t s)).2]
  · exact tr
#print axioms inverse_of_transform
end Leb
