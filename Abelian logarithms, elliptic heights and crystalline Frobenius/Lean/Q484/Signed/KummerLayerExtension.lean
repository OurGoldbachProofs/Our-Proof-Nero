import Mathlib

namespace Q484.Signed

/-- Extend a discrete-valued continuous function one fibre at a time.
The clopen neighbourhoods may overlap outside the closed subgroup. -/
theorem kummerLayerExtension {D L : Type*} [Group D] [TopologicalSpace D]
    [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    [Zero L] [TopologicalSpace L] [DiscreteTopology L]
    (N : Subgroup D) (hc : IsClosed (N : Set D)) (c : N → L) (hcont : Continuous c) :
    ∃ f : D → L, Continuous f ∧ ∀ g : N, f g = c g := by
  classical
  letI : CompactSpace ↥N := isCompact_iff_compactSpace.mp hc.isCompact
  have extend (s : Set L) (hs : s.Finite) :
      ∃ f : D → L, Continuous f ∧ ∀ g : N, c g ∈ s → f g = c g := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨f,hf,he⟩ := ih
      have hclosed (T : Set L) : IsClosed (Subtype.val '' (c ⁻¹' T) : Set D) :=
        ((isClosed_discrete T).preimage hcont).isCompact.image continuous_subtype_val |>.isClosed
      have hsub : (Subtype.val '' (c ⁻¹' {a}) : Set D) ⊆
          (Subtype.val '' (c ⁻¹' ({a} : Set L)ᶜ))ᶜ := by
        rintro _ ⟨g,hg,rfl⟩ ⟨k,hk,hkg⟩
        have e : k = g := Subtype.ext hkg
        subst k
        exact (show c g ≠ a from hk) hg
      obtain ⟨C,hC,h₁,h₂⟩ := exists_clopen_of_closed_subset_open
        (hclosed {a}) (hclosed ({a} : Set L)ᶜ).isOpen_compl hsub
      refine ⟨C.piecewise (fun _ => a) f, continuous_const.piecewise (by simp [hC.frontier_eq]) hf, ?_⟩
      intro g hg
      by_cases ha : c g = a
      · have hm : (g : D) ∈ C := h₁ ⟨g,ha,rfl⟩
        simp only [Set.piecewise, if_pos hm, ha]
      · have hm : (g : D) ∉ C := fun h => h₂ h ⟨g,ha,rfl⟩
        simp only [Set.piecewise, if_neg hm]
        exact he g ((Set.mem_insert_iff.mp hg).resolve_left ha)
  obtain ⟨f,hf,he⟩ := extend (Set.range c) (isCompact_range hcont).finite_of_discrete
  exact ⟨f,hf,fun g => he g ⟨g,rfl⟩⟩

end Q484.Signed

