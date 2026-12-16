import Q473Plus.Cad.Displacement
import Q473Plus.Cad.Core
import Q473Plus.Cad.Rational

open Set Filter Topology

namespace Q473Plus.Cad

variable {k A G L ι : Type*} [NontriviallyNormedField k] [Algebra ℚ k]
  [NormedRing A] [NormedAlgebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
  [CompleteSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LieRing L] [LieAlgebra ℚ L]

theorem fixed_event_no_interior (ρ : G →* Aˣ)
    (hLie : ∀ K : Subgroup G, IsClosed (K : Set G) →
      ∃ N : Submodule k A, IsClosed (N : Set A) ∧ ∀ Y, Y ∈ N ↔ groupTangent k ρ K Y)
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ g Y ∈ tangentCore k ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent k ρ ⊤ (f x))
    (I : ι → LieIdeal ℚ L) (ha : ∀ i, IsAtom (I i))
    (hvis : ∀ i, ∃ x ∈ I i, f x ∉ tangentCore k ρ H)
    (hcentre : ∀ x ∈ (⨆ i, I i), (∀ y ∈ (⨆ i, I i), ⁅x,y⁆ = (0 : L)) → x = 0)
    (action : L → L) (hs : ∀ x ∈ (⨆ i, I i), action x ∈ (⨆ i, I i))
    (hact : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (hmoves : ∃ x ∈ (⨆ i, I i), action x ≠ x) :
    ¬(interior (conjugacyEvent γ H)).Nonempty := by
  intro ho
  obtain ⟨T, _, ht⟩ := hLie H hc
  have core := tangentCore_ideal ρ H T ht
  have hd := patch_displacement ρ hLie hb γ H hc ho (tangentCore k ρ H)
    (fun M _ h₁ h₂ => le_tangentCore ρ H M ⟨h₁, h₂⟩) hst
  obtain ⟨x, hx, hne⟩ := hmoves
  apply hne
  refine retained_action f (tangentCore k ρ H) hbr
    (fun z Y hy => core.2 _ Y (htop z) hy) I ha hvis hcentre action hs ?_ x hx
  intro z
  rw [hact]
  exact hd _ (htop z)

end Q473Plus.Cad
