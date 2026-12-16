import Q484.Smooth.GlobalSymbol
import Q484.Stopping.TargetGridKey

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxHeartbeats 3600000

variable {β κ : Type} [Fintype β] [DecidableEq β]
    {N d k m : ℕ} [NeZero N]
local notation "P" => ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
local notation "F" => collapsedFull P (Fin k → β)

theorem globalResidueSplit (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))
    (coord : Fin m ≃ ↥F × κ)
    (l : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))
    (y : Fin k × β → Fin d → ZMod N) :
    globalResidue l.val y =
      (∑ c : P, (∏ j ∈ c.val.val, y (j.1,j.2.1) j.2.2) * (targetGridLabels e S β l).2 c) +
      ∑ i : Fin m, (∏ a, y (a,(targetGridKey e coord i a).1) (targetGridKey e coord i a).2) *
        ((targetGridLabels e S β l).1 (coord i).1).toAdd.val (coord i).2 := by
  let s := fullSelectionIndices (Fin k) (β × Fin d)
  let f := fun c : ↥(allSelections (Fin k) (β × Fin d)) =>
    (∏ j ∈ c.val, y (j.1,j.2.1) j.2.2) * l.val c
  let pair : (Fin k → β × Fin d) ≃ ↥s :=
    { toFun := fun g => fullPair (fun a => (g a).1) (fun a => (g a).2)
      invFun := fullDirectionChoice
      left_inv := fun g => fullPair_choice (fun a => (g a).1) (fun a => (g a).2)
      right_inv := fullPair_eta }
  have ht (t : Finset ↥(allSelections (Fin k) (β × Fin d))) :
      (∑ c : ↥t, f c.val) = ∑ c ∈ t, f c := by
    refine Finset.sum_bij (fun c _ => c.val) (fun c _ => c.property)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    exact fun c hc => ⟨⟨c,hc⟩, Finset.mem_univ _, rfl⟩
  have hsplit : globalResidue l.val y = (∑ c : ↥(sᶜ), f c.val) + ∑ c : ↥s, f c.val := by
    rw [ht, ht, add_comm, Finset.sum_add_sum_compl]
    rfl
  rw [hsplit]
  apply congrArg₂ (· + ·)
  · rfl
  · symm
    apply Fintype.sum_equiv ((targetGridKey e coord).trans pair)
    intro i
    rw [targetGridKey_label]
    change _ = (∏ j ∈ selectionGraph (targetGridKey e coord i), y (j.1,j.2.1) j.2.2) *
      l.val (fullPair (fun a => (targetGridKey e coord i a).1)
        (fun a => (targetGridKey e coord i a).2)).val
    rw [selectionGraph, Finset.prod_map] <;> rfl

end Q484.Smooth
