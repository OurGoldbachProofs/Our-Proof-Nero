import Q473Plus.ResidueExtension
namespace Q473Plus
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem finite_after_residue_extension (S : Set (Subgroup G)) (fin : S.Finite)
    (fg : ∀ H ∈ S, ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H))
    (d : ℕ) :
    ∃ R : Set (Subgroup G), R.Finite ∧
      ∀ H ∈ S, ∀ (K : Type) [Field K] [NumberField K]
        (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E],
        Module.finrank K E ≤ d →
        ∀ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ → Continuous ρ →
        E.fixingSubgroup.map (H.subtype.comp ρ) ∈ R := by
  obtain ⟨R,hR,hr⟩ := finite_residue_images S fin fg d
  refine ⟨R,hR,?_⟩
  intro H hH K _ _ E _ hd ρ surj cont
  have hi : 0 < E.fixingSubgroup.index := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos
  obtain ⟨ho,hp,hb⟩ := residue_extension ρ surj cont E.fixingSubgroup
    E.fixingSubgroup_isClosed hi
  rw [IntermediateField.finrank_eq_fixingSubgroup_index] at hd
  rw [← Subgroup.map_map]
  exact hr H hH _ ho hp (hb.trans hd)
end Q473Plus
