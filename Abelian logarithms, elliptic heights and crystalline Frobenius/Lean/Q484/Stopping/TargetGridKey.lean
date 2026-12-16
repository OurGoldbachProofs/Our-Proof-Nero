import Q484.Stopping.TargetGridLabels
import Q484.Stopping.TargetSample
import Q484.Smooth.GridCoefficient

namespace Q484.Stopping
open Q484.Corners Q484.Compression Q484.Smooth
noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096

variable {β κ : Type} [Fintype β] [DecidableEq β]
  {N d k m : ℕ} [NeZero N] (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))
local notation "P" => ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
local notation "F" => collapsedFull P (Fin k → β)
local notation "Y" => Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))

def targetGridKey (coord : Fin m ≃ ↥F × κ) : Fin m ≃ (Fin k → β × Fin d) :=
  (coord.trans ((collapsedEquiv P (Fin k → β)).prodCongr e.symm)).trans
    { toFun := fun p a => (p.1 a, p.2 a)
      invFun := fun g => (fun a => (g a).1, fun a => (g a).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def targetGridEmbedding (coord : Fin m ≃ ↥F × κ) : Fin m ↪ (Fin k → Option (β × Fin d)) where
  toFun i a := some (targetGridKey e coord i a)
  inj' := by
    intro i j hij
    exact (targetGridKey e coord).injective (funext fun a => Option.some.inj (congrFun hij a))

theorem targetGridKey_label (coord : Fin m ≃ ↥F × κ) (l : Y) (i : Fin m) :
    ((targetGridLabels e S β l).1 (coord i).1).toAdd.val (coord i).2 =
      l.val (fullPair (fun a => (targetGridKey e coord i a).1)
        (fun a => (targetGridKey e coord i a).2)).val := by
  have ht := targetGridLabels_full e S l (coord i).1 (e.symm (coord i).2)
  rw [e.apply_symm_apply] at ht
  exact ht

end
end Q484.Stopping



