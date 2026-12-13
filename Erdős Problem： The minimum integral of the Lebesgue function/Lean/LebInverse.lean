import LebInverseReal
import LebInverseTwo
open Real Filter
noncomputable section
namespace Leb
set_option maxHeartbeats 1400000 in
theorem inverse :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) ∧
      (∀ t s, L t s = L s t) ∧ (∀ t s, 0 ≤ L t s) ∧
      (∀ t s, L t s ≤ 2*K (delta M n) t s) ∧
      (∀ t s, smooth (r n) (fun u => smooth (r n) (L u) s) t =
        H (h n) (delta M n) (a (t-s)) (a (t+s))) := by
  apply inverse_of_transform
  filter_upwards [inverse_moment] with M hM
  filter_upwards [hM] with n hn
  obtain ⟨hh,hδ,hd,hu,ratio,moment⟩ := hn
  have cont : ContinuousOn (Function.uncurry (zH (h n) (delta M n))) {p : ℂ × ℂ | |p.1.im| ≤ h n ∧ |p.2.im| ≤ h n} := zH_continuous hh hδ hd hu
  have symm := zH_symm (h n) (delta M n)
  intro t s
  exact (smooth_inversePair hh cont symm (zH_periodic_right _ _)
      (fun _ hz _ hw => zH_diff_right hh hδ hd hu hz hw) t s).trans
      (congrArg Complex.re (zH_real _ _ _ _))
#print axioms inverse
end Leb
