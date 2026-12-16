import Q473Plus.Cad.Core

open Filter Topology

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem restrict_tangent (ρ : G →* Aˣ) (U : Subgroup G) (hu : IsOpen (U : Set G))
    (H : Subgroup G) (X : A) :
    groupTangent k (ρ.comp U.subtype) (H.comap U.subtype) X ↔ groupTangent k ρ H X := by
  classical
  constructor
  · rintro ⟨f, hf, hc, hm, hd⟩
    exact ⟨fun t => (f t : G), by simp [hf], continuous_subtype_val.continuousAt.comp hc,
      hm, hd⟩
  · rintro ⟨f, hf, hc, hm, hd⟩
    let u : k → U := fun t => if h : f t ∈ U then ⟨f t, h⟩ else 1
    have hz : u 0 = 1 := by simp [u, hf]
    have he : ∀ᶠ t in 𝓝 (0 : k), (u t : G) = f t := by
      have hh : ∀ᶠ t in 𝓝 (0 : k), f t ∈ U := hc (hu.mem_nhds (by rw [hf]; exact U.one_mem))
      exact hh.mono fun t h => by simp [u, h]
    refine ⟨u, hz, ?_, ?_, ?_⟩
    · rw [ContinuousAt, tendsto_subtype_rng, hz]
      have hlim : Tendsto f (𝓝 0) (𝓝 1) := by simpa [ContinuousAt, hf] using hc
      exact hlim.congr' (he.mono fun _ h => h.symm)
    · filter_upwards [he, hm] with t ht h
      change (u t : G) ∈ H
      rwa [ht]
    · apply hd.congr_of_eventuallyEq
      filter_upwards [he] with t ht
      change (ρ (u t : G) : A) = (ρ (f t) : A)
      rw [ht]

theorem restrict_core (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (U : Subgroup G) (hu : IsOpen (U : Set G)) (H : Subgroup G) :
    tangentCore k (ρ.comp U.subtype) (H.comap U.subtype) = tangentCore k ρ H := by
  have ht (X : A) : groupTangent k (ρ.comp U.subtype) ⊤ X ↔ groupTangent k ρ ⊤ X := by
    simpa using (restrict_tangent (k := k) ρ U hu ⊤ X)
  have he (M : Submodule k A) :
      IsTangentIdeal (ρ.comp U.subtype) (H.comap U.subtype) M ↔ IsTangentIdeal ρ H M := by
    simp only [IsTangentIdeal, restrict_tangent ρ U hu, ht]
  apply le_antisymm
  · apply iSup_le
    exact fun M => le_tangentCore ρ H M.val ((he _).1 M.property)
  · apply iSup_le
    exact fun M => le_tangentCore _ _ M.val ((he _).2 M.property)

end Q473Plus.Cad
