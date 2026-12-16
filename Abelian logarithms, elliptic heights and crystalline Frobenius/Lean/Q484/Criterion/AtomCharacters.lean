import Q484.Corners.LocalAtom
import Q484.Criterion.RegisterPhase

namespace Q484.Criterion
open Q484.Compression Q484.Corners Q484.Smooth Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem atomCharacters {α β γ L : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    {N n₀ : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) (label : L ≃ ↥Λ) (eγ : (α → γ) ≃ Fin n₀) :
    let S := allSelections α (β × γ)
    let P := ↥((fullSelectionIndices α (β × γ))ᶜ)
    let F := collapsedFull P (α → β)
    let e := collapsedEquiv P (α → β)
    let δ := fun (a : ↥S) (j : ↥F) (i : Fin n₀) => fullDelta ℤ a (e j) (eγ.symm i)
    let c := fun a : ↥S => Complex.log (ZMod.stdAddChar
      (∑ q : P, properDelta (ZMod N) a q * p q))
    let A := gridLabelA F (fun _ t i => (label t).val (eγ.symm i))
    let t := fun j : ↥F => label.symm (l (e j))
    (∀ a, Complex.exp (c a) = ZMod.stdAddChar (∑ q : P, properDelta (ZMod N) a q * p q)) ∧
    (∀ a j, Complex.exp (A j (t j) (δ a j)) =
      ZMod.stdAddChar (∑ g, fullDelta (ZMod N) a (e j) g * (l (e j)).val g)) := by
  intro S P F e δ c A t
  constructor
  · intro a
    apply Complex.exp_log
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    exact Complex.exp_ne_zero _
  · intro a j
    dsimp only [A, t]
    rw [gridLabelA, fourierLift_exp, ← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply]
    change ZMod.stdAddChar (∑ i, (δ a j i : ZMod N) *
      (label (label.symm (l (e j)))).val (eγ.symm i)) = _
    apply congrArg (fun x : ZMod N => ZMod.stdAddChar x)
    rw [← eγ.sum_comp (fun i => (δ a j i : ZMod N) *
      (label (label.symm (l (e j)))).val (eγ.symm i))]
    simp [δ, fullDelta, apply_ite]

end Q484.Criterion
