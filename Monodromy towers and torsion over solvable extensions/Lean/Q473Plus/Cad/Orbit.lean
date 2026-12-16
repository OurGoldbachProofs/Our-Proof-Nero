import Q473Plus.Cad.Ideal
import Q473Plus.Cad.Kernel

open Filter Topology

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The orbit-generated group contains all local commutators, so its
tangent contains the difference of identity and the adjoint action. -/
theorem orbit_difference (ρ : G →* Aˣ) (U : Subgroup G) (δ : G)
    (hu : IsOpen (U : Set G)) (X : A) (hx : groupTangent k ρ ⊤ X) :
    groupTangent k ρ (closedLoopGroup U δ) (X - (ρ δ : A) * X * (ρ δ⁻¹ : A)) := by
  obtain ⟨f, hf, hc, _, hd⟩ := hx
  refine ⟨fun t => f t * δ * (f t)⁻¹ * δ⁻¹, by simp [hf],
    ((hc.mul continuousAt_const).mul hc.inv).mul continuousAt_const, ?_, ?_⟩
  · have ht : ∀ᶠ t in 𝓝 (0 : k), f t ∈ U :=
      hc (hu.mem_nhds (by rw [hf]; exact U.one_mem))
    filter_upwards [ht] with t h
    have hgen (u : G) (hU : u ∈ U) : u * δ * u⁻¹ ∈ closedLoopGroup U δ := by
      apply (Subgroup.closure (loopConjugates U δ)).le_topologicalClosure
      apply Subgroup.subset_closure
      exact ⟨u, hU, rfl⟩
    have hδ : δ ∈ closedLoopGroup U δ := by simpa using hgen 1 U.one_mem
    exact (closedLoopGroup U δ).mul_mem (hgen _ h) ((closedLoopGroup U δ).inv_mem hδ)
  · have hh := commutator_tangent (fun t => (ρ (f t) : A))
      (fun t => (↑((ρ (f t))⁻¹ : Aˣ) : A)) X (ρ δ : A) (↑((ρ δ)⁻¹ : Aˣ) : A)
      hd (inverse_curve ρ f hf X hd).differentiableAt
      (by simp [hf]) (by simp [hf]) (Eventually.of_forall fun t => by simp) (by simp)
    simpa only [map_mul, map_inv, Units.val_mul] using hh

end Q473Plus.Cad
