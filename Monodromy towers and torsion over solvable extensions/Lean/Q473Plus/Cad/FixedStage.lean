import Q473Plus.Cad.StableLevel
import Q473Plus.Cad.LogChart
import Q473Plus.Cad.KernelTangent

open LieAlgebra Set

namespace Q473Plus.Cad

variable {k A G L V : Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [NormedRing A] [CompleteSpace A] [NormedAlgebra k A] [FiniteDimensional k A]
  [Algebra ℚ A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [LieRing V] [LieAlgebra k V] [IsSemisimple k V] [Module.Finite k V]

theorem fixed_stage (ρ : G →* Aˣ) (hc : Continuous fun g => (ρ g : A))
    (H N : Subgroup G) (hcN : IsClosed (N : Set G)) (logarithm : G → A)
    (hn : logChartAtOne k ρ logarithm N) (hh : logChartAtOne k ρ logarithm H)
    (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (hspan : Submodule.span k (Set.range f) = curveSpace k ρ ⊤)
    (hf : ∀ g ∈ N, ∀ y ∈ retainedSum D, (ρ g : A) * f y = f y * (ρ g : A))
    (u : V →ₗ[k] A) (hu : LinearMap.range u = curveSpace k ρ ⊤)
    (hb : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (T : ℕ → Set G) (ht : ∀ j, IsClosed (T j)) (hm : Antitone T)
    (hi : (⋂ j, T j) = (H : Set G)) :
    ∃ b, ∀ j ≥ b, (∀ g ∈ T j, ∀ Y ∈ tangentCore k ρ H,
      adjointMatrix ρ g Y ∈ tangentCore k ρ H) ∧ (N : Set G) ∩ T j = (N : Set G) ∩ H := by
  have hle := kernel_tangent_le ρ H N f D hd hspan hf u hu hb
  have hcore := tangentCore_ideal ρ H (curveSpace k ρ H) (fun _ => Iff.rfl)
  have hcl := kernel_difference_closed ρ logarithm N H hcN hn hh
    (fun x hx => hcore.1 x (hle hx))
  obtain ⟨b₁, hs⟩ := stable_level ρ hc H u hb (by rw [hu]; exact fun _ => Iff.rfl) T ht hm hi
  obtain ⟨b₂, he⟩ := fixed_level T ht hm H N ⊤ hi isOpen_univ le_top hcl
  exact ⟨max b₁ b₂, fun j hj => ⟨hs j ((le_max_left _ _).trans hj),
    (he j ((le_max_right _ _).trans hj)).2⟩⟩

end Q473Plus.Cad
