import Q473Plus.Cad.Orbit
import Q473Plus.Cad.FixedSheets

open Filter Topology Set

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- What the closed subgroup theorem contributes: the ambient matrix
tangents to a closed subgroup form a closed linear subspace. The ideal
property and the adjoint displacement inclusion are proved here. -/
theorem patch_ideal (ρ : G →* Aˣ)
    (hLie : ∀ K : Subgroup G, IsClosed (K : Set G) →
      ∃ N : Submodule k A, IsClosed (N : Set A) ∧ ∀ Y, Y ∈ N ↔ groupTangent k ρ K Y)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (ho : (interior (conjugacyEvent γ H)).Nonempty) :
    ∃ (g : G) (N : Submodule k A), IsClosed (N : Set A) ∧
      (∀ Y ∈ N, groupTangent k ρ H Y) ∧
      (∀ X Y, groupTangent k ρ ⊤ X → Y ∈ N → X * Y - Y * X ∈ N) ∧
      (∀ X, groupTangent k ρ ⊤ X →
        X - (ρ (g⁻¹ * γ * g) : A) * X * (ρ ((g⁻¹ * γ * g)⁻¹) : A) ∈ N) := by
  obtain ⟨g, U, hu, hle, _⟩ := patch_normal_closure hb γ H hc ho
  let δ := g⁻¹ * γ * g
  have hclosed : IsClosed (closedLoopGroup U δ : Set G) :=
    (Subgroup.closure (loopConjugates U δ)).isClosed_topologicalClosure
  obtain ⟨N, hn, he⟩ := hLie (closedLoopGroup U δ) hclosed
  refine ⟨g, N, hn, ?_, tangent_ideal ρ _ U hu ?_ N hn he, ?_⟩
  · intro Y hy
    obtain ⟨f, hf, hcont, hmem, hd⟩ := (he Y).1 hy
    exact ⟨f, hf, hcont, hmem.mono fun _ h => hle h, hd⟩
  · intro a ha b h
    exact conjugate_closedLoopGroup ha h
  · intro X hx
    exact (he _).2 (orbit_difference ρ U δ hu X hx)

end Q473Plus.Cad
