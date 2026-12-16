import Q484.Compression.FullDirection

namespace Q484.Compression

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private def graphIndex (f : α → β) : ↥(fullSelectionIndices α β) :=
  ⟨⟨selectionGraph f, (mem_allSelections _).mpr (selectionGraph_valid f)⟩,
    (mem_fullSelectionIndices _).mpr ((mem_fullSelections_iff _).mpr
      ⟨selectionGraph_valid f, fun a => ⟨f a, (mem_selectionGraph _ _ _).mpr rfl⟩⟩)⟩

noncomputable def fullPairEquiv (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] :
    ↥(fullSelectionIndices α (β × γ)) ≃ (α → β) × (α → γ) where
  toFun q := (fun a => (fullDirectionChoice q a).1, fun a => (fullDirectionChoice q a).2)
  invFun u := graphIndex fun a => (u.1 a, u.2 a)
  left_inv q := Subtype.ext (Subtype.ext (fullDirectionChoice_graph q))
  right_inv u := by
    let f := fun a => (u.1 a, u.2 a)
    have h : fullDirectionChoice (graphIndex f) = f :=
      selectionGraph_injective (fullDirectionChoice_graph (graphIndex f))
    exact Prod.ext (funext fun a => congrArg Prod.fst (congrFun h a))
      (funext fun a => congrArg Prod.snd (congrFun h a))

theorem fullPairEquiv_apply (q : ↥(fullSelectionIndices α (β × γ))) :
    fullPairEquiv α β γ q =
      (fun a => (fullDirectionChoice q a).1, fun a => (fullDirectionChoice q a).2) := rfl

theorem fullPairEquiv_prod {M : Type*} [CommMonoid M]
    (q : ↥(fullSelectionIndices α (β × γ))) (r : α × (β × γ) → M) :
    (∏ i ∈ q.val.val, r i) = ∏ a, r (a, fullDirectionChoice q a) := by
  rw [← fullDirectionChoice_graph q, selectionGraph, Finset.prod_map]
  rfl

end Q484.Compression
