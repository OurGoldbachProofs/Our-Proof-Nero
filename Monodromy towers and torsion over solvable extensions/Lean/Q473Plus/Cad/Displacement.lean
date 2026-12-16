import Q473Plus.Cad.Patch

open Set Filter Topology

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

def adjointMatrix (ρ : G →* Aˣ) (g : G) (X : A) : A :=
  (ρ g : A) * X * (ρ g⁻¹ : A)

theorem adjointMatrix_mul (ρ : G →* Aˣ) (a b : G) (X : A) :
    adjointMatrix ρ (a * b) X = adjointMatrix ρ a (adjointMatrix ρ b X) := by
  simp only [adjointMatrix, mul_inv_rev, map_mul, Units.val_mul, mul_assoc]

theorem patch_displacement (ρ : G →* Aˣ)
    (hLie : ∀ K : Subgroup G, IsClosed (K : Set G) →
      ∃ N : Submodule k A, IsClosed (N : Set A) ∧ ∀ Y, Y ∈ N ↔ groupTangent k ρ K Y)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (ho : (interior (conjugacyEvent γ H)).Nonempty)
    (N : Submodule k A)
    (hmax : ∀ M : Submodule k A, IsClosed (M : Set A) →
      (∀ Y ∈ M, groupTangent k ρ H Y) →
      (∀ X Y, groupTangent k ρ ⊤ X → Y ∈ M → X * Y - Y * X ∈ M) → M ≤ N)
    (hst : ∀ g : G, ∀ Y ∈ N, adjointMatrix ρ g Y ∈ N) :
    ∀ X, groupTangent k ρ ⊤ X → X - adjointMatrix ρ γ X ∈ N := by
  obtain ⟨g, M, hm, hsub, hideal, hmove⟩ := patch_ideal ρ hLie hb γ H hc ho
  intro X hx
  have hY : groupTangent k ρ ⊤ (adjointMatrix ρ g⁻¹ X) :=
    tangent_conjugate ρ ⊤ g⁻¹ (fun _ _ => Subgroup.mem_top _) X hx
  have h := hst g _ (hmax M hm hsub hideal (hmove _ hY))
  have hsub' (x y : A) :
      adjointMatrix ρ g (x - y) = adjointMatrix ρ g x - adjointMatrix ρ g y := by
    simp only [adjointMatrix, mul_sub, sub_mul]
  change adjointMatrix ρ g (adjointMatrix ρ g⁻¹ X -
    adjointMatrix ρ (g⁻¹ * γ * g) (adjointMatrix ρ g⁻¹ X)) ∈ N at h
  rw [hsub', ← adjointMatrix_mul, ← adjointMatrix_mul, ← adjointMatrix_mul,
    mul_inv_cancel, show g * (g⁻¹ * γ * g) * g⁻¹ = γ by group] at h
  simpa [adjointMatrix] using h

end Q473Plus.Cad
