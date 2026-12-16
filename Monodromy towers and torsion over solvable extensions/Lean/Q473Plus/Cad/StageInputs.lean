import Q473Plus.Cad.OpenRestriction
import Q473Plus.Cad.KernelAction

namespace Q473Plus.Cad

variable {k A G L : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Algebra ℚ A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]

theorem stage_inputs (ρ : G →* Aˣ) (U : Subgroup G) (hu : IsOpen (U : Set G))
    (H : Subgroup G) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L)
    (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (hs : ∀ g ∈ U, ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ g Y ∈ tangentCore k ρ H)
    (γ : U) (action : L ≃ₗ⁅ℚ⁆ L) (ha : ∀ x, f (action x) = adjointMatrix ρ γ.val (f x)) :
    (∀ x, x ∈ D ↔ f x ∈ tangentCore k (ρ.comp U.subtype) (H.comap U.subtype)) ∧
    (∀ g : U, ∀ Y ∈ tangentCore k (ρ.comp U.subtype) (H.comap U.subtype),
      adjointMatrix (ρ.comp U.subtype) g Y ∈ tangentCore k (ρ.comp U.subtype) (H.comap U.subtype)) ∧
    ∃ P : Equiv.Perm (retainedSum D), ∀ x, (P x).val = action x.val := by
  rw [restrict_core k ρ U hu H]
  exact ⟨hd, fun g => hs _ g.property,
    induced_permutation ρ H f D hd γ.val action ha (hs _ γ.property) (hs _ (U.inv_mem γ.property))⟩

end Q473Plus.Cad
