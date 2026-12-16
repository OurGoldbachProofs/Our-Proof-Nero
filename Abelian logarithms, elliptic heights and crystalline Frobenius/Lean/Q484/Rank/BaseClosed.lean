import Q484.Rank.BaseSupport

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

set_option backward.isDefEq.respectTransparency false in
theorem baseSupport_closed (x : A.pointsOver K) :
    IsClosed ({baseSupport A K x} :
      Set ↥(pullback A.variety.hom (fieldSpecMap ℚ K) : Scheme)) := by
  have : IsClosedImmersion (baseLift A K x ≫ pullback.snd A.variety.hom
      (fieldSpecMap ℚ K)) := by
    rw [baseLift_snd]
    infer_instance
  have : IsClosedImmersion (baseLift A K x) :=
    IsClosedImmersion.of_comp (baseLift A K x) (pullback.snd _ _)
  have he : Set.range (baseLift A K x) = {baseSupport A K x} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hz : z = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
      rw [hz]
      exact Set.mem_singleton _
    · rintro (rfl : y = baseSupport A K x)
      exact ⟨(⊥ : PrimeSpectrum K), rfl⟩
  rw [← he]
  exact (Scheme.Hom.isClosedEmbedding (baseLift A K x)).isClosed_range

theorem baseTopology_t1_of_injective (hi : Function.Injective (baseSupport A K)) :
    letI := baseTopology A K
    T1Space (A.pointsOver K) := by
  letI := baseTopology A K
  have hc : Topology.IsInducing (baseSupport A K) := ⟨rfl⟩
  constructor
  intro x
  have he : (baseSupport A K) ⁻¹' {baseSupport A K x} = {x} := by
    ext y
    exact hi.eq_iff
  rw [← he]
  exact (baseSupport_closed A K x).preimage hc.continuous

end Q484.Rank
