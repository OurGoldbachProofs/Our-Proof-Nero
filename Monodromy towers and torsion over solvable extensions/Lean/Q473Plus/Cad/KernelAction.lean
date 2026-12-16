import Q473Plus.Cad.ActualFactors
import Q473Plus.Cad.Displacement

namespace Q473Plus.Cad

variable {k A G L : Type*} [NontriviallyNormedField k]
  [NormedRing A] [NormedAlgebra k A] [Algebra ℚ A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra.IsSemisimple ℚ L]

theorem induced_permutation (ρ : G →* Aˣ) (H : Subgroup G)
    (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (γ : G) (action : L ≃ₗ⁅ℚ⁆ L) (ha : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (hs : ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ γ Y ∈ tangentCore k ρ H)
    (hi : ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ γ⁻¹ Y ∈ tangentCore k ρ H) :
    ∃ P : Equiv.Perm (retainedSum D), ∀ x, (P x).val = action x.val := by
  have h (x : L) : action x ∈ D ↔ x ∈ D := by
    rw [hd, hd, ha]
    refine ⟨fun hx => ?_, hs _⟩
    simpa [adjointMatrix, mul_assoc] using hi _ hx
  exact ⟨factorPermutation D action h, fun _ => rfl⟩

end Q473Plus.Cad
