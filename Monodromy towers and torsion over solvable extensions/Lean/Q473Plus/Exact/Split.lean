import Q473Plus.Exact.Quotient

namespace Q473Plus.Exact
open Filter

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def differencesOn (a : I → Module.End R V) (L : Submodule R V) (H : Set I) :
    Submodule R V := ⨆ i : H, L.map (a i - LinearMap.id)

theorem differencesOn_le (a : I → Module.End R V) (L T : Submodule R V) (H : Set I) :
    differencesOn a L H ≤ T ↔ ∀ i ∈ H, ∀ x ∈ L, a i x - x ∈ T := by
  rw [differencesOn,iSup_le_iff]
  constructor
  · intro h i hi x hx
    exact h ⟨i,hi⟩ ⟨x,hx,rfl⟩
  · intro h i x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h i i.property y hy

theorem splitDifferences (a : I → Module.End R V) (L : Submodule R V) (H C : Set I)
    (sub : C ⊆ H) (P : Module.End R V)
    (comm : ∀ i ∈ H, ∀ x, P (a i x) = a i (P x))
    (bound : ∀ i ∈ H, ∀ x ∈ L, (a i x - x) - P (a i x - x) ∈ differencesOn a L C) :
    differencesOn a L H = differencesOn a L C ⊔ differencesOn a (L.map P) H := by
  have mem (T : Submodule R V) (S : Set I) (i : I) (hi : i ∈ S) (x : V) (hx : x ∈ T) :
      a i x - x ∈ differencesOn a T S :=
    (differencesOn_le a T _ S).mp le_rfl i hi x hx
  have le : differencesOn a L C ≤ differencesOn a L H :=
    (differencesOn_le a L _ C).mpr fun i hi => mem L H i (sub hi)
  apply le_antisymm
  · apply (differencesOn_le a L _ H).mpr
    intro i hi x hx
    refine Submodule.mem_sup.mpr ⟨_,bound i hi x hx,_,mem (L.map P) H i hi (P x)
      ⟨x,hx,rfl⟩,?_⟩
    rw [map_sub,comm i hi,sub_add_cancel]
  · refine sup_le le ((differencesOn_le a _ _ H).mpr ?_)
    rintro i hi _ ⟨x,hx,rfl⟩
    have h := (differencesOn a L H).sub_mem (mem L H i hi x hx) (le (bound i hi x hx))
    rw [sub_sub_cancel,map_sub,comm i hi] at h
    exact h

end Q473Plus.Exact

