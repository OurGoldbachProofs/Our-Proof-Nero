import Q484.Corners.Finite
import Q484.Compression.FullDirection

noncomputable section
namespace Q484.Corners
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 2048

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {N : ℕ}

def fullPair (f : α → β) (g : α → γ) : ↥(fullSelectionIndices α (β × γ)) :=
  ⟨⟨selectionGraph (fun a => (f a, g a)), (mem_allSelections _).mpr
      (selectionGraph_valid _)⟩,
    (mem_fullSelectionIndices _).mpr ((mem_fullSelections_iff _).mpr
      ⟨selectionGraph_valid _, fun a => ⟨(f a, g a), by simp⟩⟩)⟩

theorem fullPair_choice (f : α → β) (g : α → γ) :
    fullDirectionChoice (fullPair f g) = fun a => (f a, g a) :=
  selectionGraph_injective (fullDirectionChoice_graph (fullPair f g))

theorem fullPair_eta (q : ↥(fullSelectionIndices α (β × γ))) :
    fullPair (fun a => (fullDirectionChoice q a).1)
      (fun a => (fullDirectionChoice q a).2) = q :=
  Subtype.ext (Subtype.ext (fullDirectionChoice_graph q))

variable (β) (Λ : Set ((α → γ) → ZMod N))

/-- Each full β-direction carries an allowed joint γ-label. -/
def allowedLabels (x : ↥(allSelections α (β × γ)) → ZMod N) : Prop :=
  ∀ f : α → β, (fun g : α → γ => x (fullPair f g).val) ∈ Λ

theorem allowedLabels_maximal :
    maximalCondition (allSelections α (β × γ)) (allowedLabels β Λ) := by
  intro x y hx h f
  have he : (fun g : α → γ => y (fullPair f g).val) =
      (fun g : α → γ => x (fullPair f g).val) := by
    funext g
    exact h _ (fullSelectionIndices_maximal _ (fullPair f g).property)
  rw [he]
  exact hx f

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def joinAllowed (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) (q : ↥(allSelections α (β × γ))) : ZMod N :=
  if h : q ∈ fullSelectionIndices α (β × γ) then
    (l (fun a => (fullDirectionChoice ⟨q,h⟩ a).1)).val
      (fun a => (fullDirectionChoice ⟨q,h⟩ a).2)
  else p ⟨q, Finset.mem_compl.mpr h⟩

theorem joinAllowed_full (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) (f : α → β) (g : α → γ) :
    joinAllowed β Λ p l (fullPair f g).val = (l f).val g := by
  unfold joinAllowed
  rw [dif_pos (fullPair f g).property]
  change (l (fun a => (fullDirectionChoice (fullPair f g) a).1)).val
      (fun a => (fullDirectionChoice (fullPair f g) a).2) = _
  rw [fullPair_choice]

def allowedLabelEquiv : Subtype (allowedLabels β Λ) ≃
    (↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × ((α → β) → ↥Λ) where
  toFun x := (fun q => x.val q.val, fun f => ⟨fun g => x.val (fullPair f g).val, x.property f⟩)
  invFun z := ⟨joinAllowed β Λ z.1 z.2, by
    intro f
    simp only [joinAllowed_full]
    exact (z.2 f).property⟩
  left_inv x := by
    apply Subtype.ext
    funext q
    dsimp only [joinAllowed]
    split
    · rename_i h
      exact congrArg (fun c : ↥(fullSelectionIndices α (β × γ)) => x.val c.val)
        (fullPair_eta ⟨q,h⟩)
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext q
      change joinAllowed β Λ z.1 z.2 q.val = z.1 q
      rw [joinAllowed, dif_neg (Finset.mem_compl.mp q.property)]
    · funext f
      apply Subtype.ext
      funext g
      exact joinAllowed_full β Λ z.1 z.2 f g

end Q484.Corners
