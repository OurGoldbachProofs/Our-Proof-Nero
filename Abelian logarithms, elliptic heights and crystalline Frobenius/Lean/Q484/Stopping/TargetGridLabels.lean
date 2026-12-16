import Q484.Stopping.TargetLabels
import Q484.Corners.LabelEquiv
import Q484.Compression.CollapsedEquiv

namespace Q484.Stopping
open Q484.Corners Q484.Compression
noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096

variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {N d : ℕ} [NeZero N] (e : (α → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))
local notation "P" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F" => collapsedFull P (α → β)
local notation "Y" => Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((α → Fin d) → ZMod N)))

def targetGridLabels (β : Type) [Fintype β] [DecidableEq β] :
    Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((α → Fin d) → ZMod N))) ≃
      (↥(collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)) → Multiplicative S) ×
      (↥((fullSelectionIndices α (β × Fin d))ᶜ) → ZMod N) :=
  (allowedLabelEquiv β _).trans ((Equiv.prodComm _ _).trans
    ((Equiv.arrowCongr (collapsedEquiv _ _).symm
      ((targetLabels e S).symm.trans (Multiplicative.ofAdd : S ≃ Multiplicative S))).prodCongr
      (Equiv.refl _)))

theorem targetGridLabels_full (l : Y) (j : ↥F) (t : α → Fin d) :
    ((targetGridLabels e S β l).1 j).toAdd.val (e t) =
    l.val (fullPair (collapsedEquiv P (α → β) j) t).val := by
  let y := ((allowedLabelEquiv β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((α → Fin d) → ZMod N))) l).2
    (collapsedEquiv P (α → β) j)
  exact congrArg (fun z => z.val t) ((targetLabels e S).apply_symm_apply y)

theorem targetGridLabels_proper (l : Y) (j : P) :
    (targetGridLabels e S β l).2 j = l.val j.val := rfl

end
end Q484.Stopping

