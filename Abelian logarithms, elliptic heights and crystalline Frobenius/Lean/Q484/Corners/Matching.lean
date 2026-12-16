import Q484.Corners.LabelEquiv
import Q484.Compression.CollapsedEquiv

noncomputable section
namespace Q484.Corners
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096

variable {α L γ : Type*} (β : Type*) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {N : ℕ}
    (Λ : Set ((α → γ) → ZMod N)) (e : L ≃ ↥Λ)


/-- The proper label joins the passive register. The full label is indexed
by the collapsed Taylor coordinate and decoded by the chosen label equivalence. -/
def matchingEquiv (W₀ : Type*) :
    (Subtype (allowedLabels β Λ) × W₀) ≃ ((↥(collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) → L) × (↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W₀) :=
  let a := (allowedLabelEquiv β Λ).trans (Equiv.prodComm _ _)
  let b := Equiv.arrowCongr (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)).symm e.symm
  ((a.trans (Equiv.prodCongr b (Equiv.refl _))).prodCongr (Equiv.refl W₀)).trans
    (Equiv.prodAssoc _ _ _)

variable {W₀ : Type*}

theorem matching_full (x : Subtype (allowedLabels β Λ)) (w : W₀) (j : ↥(collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))) (g : α → γ) :
    (e ((matchingEquiv β Λ e W₀ (x,w)).1 j)).val g =
      x.val (fullPair (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β) j) g).val := by
  change (e (e.symm ((allowedLabelEquiv β Λ x).2 (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β) j)))).val g = _
  rw [e.apply_symm_apply] <;> rfl

theorem matching_proper (x : Subtype (allowedLabels β Λ)) (w : W₀) (q : ↥((fullSelectionIndices α (β × γ))ᶜ)) :
    (matchingEquiv β Λ e W₀ (x,w)).2.1 q = x.val q.val := rfl

theorem matching_passive (x : Subtype (allowedLabels β Λ)) (w : W₀) :
    (matchingEquiv β Λ e W₀ (x,w)).2.2 = w := rfl

end Q484.Corners
