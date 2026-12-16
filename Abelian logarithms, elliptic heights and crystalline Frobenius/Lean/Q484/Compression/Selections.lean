import Mathlib

namespace Q484.Compression

variable {α β : Type*}

def validSelection (s : Finset (α × β)) : Prop :=
  ∀ a b c, (a,b) ∈ s → (a,c) ∈ s → b = c

theorem validSelection_mono {s t : Finset (α × β)} (hst : s ⊆ t)
    (ht : validSelection t) : validSelection s :=
  fun a b c hb hc => ht a b c (hst hb) (hst hc)

variable [Fintype α]

def selectionGraph (f : α → β) : Finset (α × β) :=
  Finset.univ.map ⟨fun a => (a,f a), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_selectionGraph (f : α → β) (a : α) (b : β) :
    (a,b) ∈ selectionGraph f ↔ f a = b := by
  unfold selectionGraph
  rw [Finset.mem_map]
  change (∃ i ∈ Finset.univ, (i, f i) = (a,b)) ↔ _
  simp

theorem selectionGraph_valid (f : α → β) : validSelection (selectionGraph f) := by
  intro a b c hb hc
  exact ((mem_selectionGraph f a b).mp hb).symm.trans ((mem_selectionGraph f a c).mp hc)

theorem selectionGraph_maximal (f : α → β) {s : Finset (α × β)}
    (hs : validSelection s) (h : selectionGraph f ⊆ s) : s = selectionGraph f := by
  apply Finset.Subset.antisymm _ h
  rintro ⟨a,b⟩ hab
  exact (mem_selectionGraph f a b).mpr (hs a _ b (h (by simp)) hab)

theorem selectionGraph_injective :
    Function.Injective (selectionGraph : (α → β) → Finset (α × β)) := by
  intro f g h
  funext a
  apply (mem_selectionGraph f a (g a)).mp
  rw [h]
  simp

theorem selection_extends [Nonempty β] {s : Finset (α × β)} (hs : validSelection s) :
    ∃ f : α → β, s ⊆ selectionGraph f := by
  classical
  have h : ∀ a : α, ∃ b : β, ∀ c, (a,c) ∈ s → b = c := by
    intro a
    by_cases ha : ∃ b, (a,b) ∈ s
    · obtain ⟨b,hb⟩ := ha
      exact ⟨b, fun c => hs a b c hb⟩
    · exact ⟨Classical.arbitrary β, fun c hc => (ha ⟨c,hc⟩).elim⟩
  choose f hf using h
  refine ⟨f, ?_⟩
  rintro ⟨a,b⟩ hab
  exact (mem_selectionGraph f a b).mpr (hf a b hab)

variable [Fintype β]

open scoped Classical in
noncomputable def allSelections (α β : Type*) [Fintype α] [Fintype β] :
    Finset (Finset (α × β)) :=
  Finset.univ.filter validSelection

@[simp] theorem mem_allSelections (s : Finset (α × β)) :
    s ∈ allSelections α β ↔ validSelection s := by
  classical
  simp [allSelections]

open scoped Classical in
noncomputable def fullSelections (α β : Type*) [Fintype α] [Fintype β] :
    Finset (Finset (α × β)) :=
  Finset.univ.map ⟨selectionGraph, selectionGraph_injective⟩

theorem mem_fullSelections_iff (s : Finset (α × β)) :
    s ∈ fullSelections α β ↔ validSelection s ∧ ∀ a, ∃ b, (a,b) ∈ s := by
  classical
  simp only [fullSelections, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨selectionGraph_valid f, fun a => ⟨f a, by simp⟩⟩
  · rintro ⟨hs,h⟩
    choose f hf using h
    refine ⟨f, (selectionGraph_maximal f hs ?_).symm⟩
    rintro ⟨a,b⟩ hab
    rw [← (mem_selectionGraph f a b).mp hab]
    exact hf a

theorem card_fullSelections (α β : Type*) [Fintype α] [Fintype β] :
    (fullSelections α β).card = Fintype.card β ^ Fintype.card α := by
  classical
  simp [fullSelections]

noncomputable def fullSelectionIndices (α β : Type*) [Fintype α] [Fintype β] :
    Finset ↥(allSelections α β) :=
  (fullSelections α β).attach.map
    (show ↥(fullSelections α β) ↪ ↥(allSelections α β) from
      ⟨fun x => ⟨x.val, (mem_allSelections _).mpr ((mem_fullSelections_iff _).mp x.property).1⟩,
        fun _ _ h => by
          apply Subtype.ext
          exact congrArg (fun y : ↥(allSelections α β) => y.val) h⟩)

@[simp] theorem mem_fullSelectionIndices (q : ↥(allSelections α β)) :
    q ∈ fullSelectionIndices α β ↔ q.val ∈ fullSelections α β := by
  rw [fullSelectionIndices, Finset.mem_map]
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := h
    exact x.property
  · intro h
    exact ⟨⟨q.val,h⟩, Finset.mem_attach _ _, rfl⟩

theorem card_fullSelectionIndices (α β : Type*) [Fintype α] [Fintype β] :
    (fullSelectionIndices α β).card = Fintype.card β ^ Fintype.card α := by
  rw [fullSelectionIndices, Finset.card_map, Finset.card_attach, card_fullSelections]

theorem fullSelectionIndices_maximal (q : ↥(allSelections α β))
    (hq : q ∈ fullSelectionIndices α β) (c : ↥(allSelections α β))
    (h : q.val ⊆ c.val) : c = q := by
  have hc := (mem_allSelections _).mp c.property
  have ht := ((mem_fullSelections_iff _).mp ((mem_fullSelectionIndices _).mp hq)).2
  apply Subtype.ext
  apply Finset.Subset.antisymm _ h
  rintro ⟨a,b⟩ hb
  obtain ⟨b',hb'⟩ := ht a
  rw [hc a b b' hb (h hb')]
  exact hb'

end Q484.Compression
