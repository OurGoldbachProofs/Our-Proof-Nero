import Q473Plus.ResidueField
import Q473Plus.EnlargedImages

namespace Q473Plus
open Q473.Main Q473.Fields
variable {g d : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem specialized_images (σ : ∀ i : Member g d, Gal i.K →* G)
    (S : Set (Subgroup G)) (fin : S.Finite)
    (fg : ∀ H ∈ S, ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H))
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ ∧ Continuous ρ ∧ ∃ a : G,
          ((MulAut.conj a).toMonoidHom.comp (σ i)).range =
          E.fixingSubgroup.map (H.subtype.comp ρ)) :
    ∃ R : Set (Subgroup G), R.Finite ∧
      ∀ i, ∃ a : G, ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ R := by
  obtain ⟨R,hR,h⟩ := finite_after_residue_extension S fin fg d
  refine ⟨R,hR,?_⟩
  intro i
  obtain ⟨H,hH,K,k,n,E,f,hd,ρ,s,c,a,e⟩ := fibres i
  exact ⟨a, e.symm ▸ h H hH K E hd ρ s c⟩

end Q473Plus
