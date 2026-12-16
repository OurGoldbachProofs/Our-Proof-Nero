import Mathlib

namespace Q484.Crystal

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- Every translate of the least bad set contains it and has at most its cardinality. -/
theorem defect_stable (s : Finset α) (bad : Finset α → Prop)
    (h : ∀ t, bad t ↔ s ⊆ t)
    (hinv : ∀ g : G, ∀ t, bad (t.image (fun x => g • x)) ↔ bad t)
    (g : G) : s.image (fun x => g • x) = s := by
  have hbad : bad s := (h s).mpr (Finset.Subset.refl s)
  have hsub : s ⊆ s.image (fun x => g • x) :=
    (h _).mp ((hinv g s).mpr hbad)
  exact (Finset.eq_of_subset_of_card_le hsub Finset.card_image_le).symm

/-- Each bad set contains the entire orbit of any point in the least bad set. -/
theorem defect_orbit (s : Finset α) (bad : Finset α → Prop)
    (h : ∀ t, bad t ↔ s ⊆ t) (hs : s.Nonempty)
    (hinv : ∀ g : G, ∀ t, bad (t.image (fun x => g • x)) ↔ bad t)
    (t : Finset α) (ht : bad t) : ∃ x : α, ∀ g : G, g • x ∈ t := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨x, fun g => (h t).mp ht ?_⟩
  rw [← defect_stable s bad h hinv g]
  exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

end Q484.Crystal
