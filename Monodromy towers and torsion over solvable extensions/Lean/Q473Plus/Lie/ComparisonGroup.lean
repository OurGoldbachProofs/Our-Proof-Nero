import Mathlib
namespace Q473Plus.Lie
variable {G H : Type} [Group G] [Group H]

theorem comparison_group (π : G →* H) (U D : Subgroup G) (sub : U ≤ D)
    (S : Subgroup G) (near : ∀ g ∈ U, ∃ z ∈ D, z ∈ S ∧ π z = π g) :
    ∃ V : Subgroup G, V ≤ D ∧ V ≤ S ∧ V.map π = U.map π := by
  refine ⟨(D ⊓ S) ⊓ (U.map π).comap π,inf_le_left.trans inf_le_left,
    inf_le_left.trans inf_le_right,le_antisymm ?_ ?_⟩
  · exact Subgroup.map_le_iff_le_comap.mpr inf_le_right
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,hs,e⟩ := near g hg
    exact ⟨z,⟨⟨hz,hs⟩,show π z ∈ U.map π from ⟨g,hg,e.symm⟩⟩,e⟩

theorem obstruct_coordinate (π : G →* H) (U D : Subgroup G) (sub : U ≤ D)
    {ι J M : Type} (S : ι → Subgroup G) (P : J → M → Prop) (L : Set M)
    (forbid : ∀ V : Subgroup G, V ≤ D → V.map π = U.map π → ∀ i, ¬ V ≤ S i)
    (lift : (∀ j, ∀ x ∈ L, P j x) →
      ∃ i, ∀ g ∈ U, ∃ z ∈ D, z ∈ S i ∧ π z = π g) :
    ∃ j, ∃ x ∈ L, ¬ P j x := by
  by_contra! h
  obtain ⟨i,near⟩ := lift h
  obtain ⟨V,hd,hs,eq⟩ := comparison_group π U D sub (S i) near
  exact forbid V hd eq i hs
end Q473Plus.Lie
