import Mathlib

namespace Q484.Geometry
open TopologicalSpace

variable {H : Type*} [AddCommGroup H] [TopologicalSpace H]
  (tr : ∀ a : H, Continuous (fun x : H => a + x))
  (inv : Continuous (fun x : H => -x))

/-- Paper lines 4130 and 4160. Zariski translations are separately continuous. -/
def identityComponentSubgroup : AddSubgroup H where
  carrier := connectedComponent (0 : H)
  zero_mem' := mem_connectedComponent
  add_mem' := by
    intro a b ha hb
    change a ∈ connectedComponent (0 : H) at ha
    change a + b ∈ connectedComponent (0 : H)
    rw [connectedComponent_eq ha]
    simpa only [add_zero] using (tr a).mapsTo_connectedComponent 0 hb
  neg_mem' := by
    intro a ha
    change -a ∈ connectedComponent (0 : H)
    simpa only [neg_zero] using inv.mapsTo_connectedComponent 0 ha

/-- The irreducible pieces of a finite cover each map to a single coset. -/
theorem finite_identityComponent_quotient [NoetherianSpace H] :
    Finite (H ⧸ identityComponentSubgroup tr inv) := by
  obtain ⟨S, hfin, _, hirr, hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := H) isClosed_univ
  letI : Finite S := hfin.to_subtype
  choose p hp using fun s : S => (hirr s.val s.property).nonempty
  refine Finite.of_surjective (fun s : S =>
    (QuotientAddGroup.mk (p s) : H ⧸ identityComponentSubgroup tr inv)) ?_
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx : x ∈ ⋃₀ S := hcover ▸ Set.mem_univ x
  obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
  refine ⟨⟨s, hs⟩, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change p ⟨s, hs⟩ - x ∈ connectedComponent (0 : H)
  have h := (hirr s hs).isConnected.subset_connectedComponent hxs (hp ⟨s, hs⟩)
  rw [sub_eq_add_neg, add_comm]
  simpa only [neg_add_cancel] using
    (tr (-x)).mapsTo_connectedComponent x h

end Q484.Geometry
