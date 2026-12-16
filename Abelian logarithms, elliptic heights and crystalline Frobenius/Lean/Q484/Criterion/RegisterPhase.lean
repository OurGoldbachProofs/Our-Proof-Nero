import Q484.Readout.LabelGrid
import Q484.Compression.ReadoutCharacter

namespace Q484.Criterion
open Q484.Readout

variable {σ Λ G : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [AddCommGroup G] {n₀ N : ℕ} [NeZero N]
    (full : Finset σ) (S : AddSubgroup G) (r : G →+ (Fin n₀ → ZMod N))
    (label : Λ ≃ S) (l : ↥full → Λ) (δ : ↥full → Fin n₀ → ℤ) (j : ↥full)

theorem registerPhase :
    Complex.exp (gridLabelA full (fun _ t => r (label t).val) j (l j) (δ j)) =
      ZMod.stdAddChar (∑ g, (δ j g : ZMod N) * r (label (l j)).val g) := by
  rw [gridLabelA, fourierLift_exp, ← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
  rfl

theorem registerPhaseEquiv {ι : Type} [Fintype ι] (e : ι ≃ Fin n₀) :
    Complex.exp (gridLabelA full (fun _ t => r (label t).val) j (l j) (δ j)) =
      ZMod.stdAddChar (∑ g, (δ j (e g) : ZMod N) * r (label (l j)).val (e g)) := by
  rw [registerPhase full S r label l δ j]
  exact congrArg (fun x : ZMod N => ZMod.stdAddChar x)
    (e.sum_comp (fun i => (δ j i : ZMod N) * r (label (l j)).val i)).symm

end Q484.Criterion
