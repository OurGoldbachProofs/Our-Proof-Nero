import Mathlib

namespace Q484.Geometry
open PrimeSpectrum

/-- In dimension zero each principal open is stable under specialization.
As the image of a localization it is therefore closed. -/
theorem connectedField (R : Type*) [CommRing R] [Nontrivial R] [IsReduced R]
    [Ring.KrullDimLE 0 R] [ConnectedSpace (PrimeSpectrum R)] : IsField R := by
  apply PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
  have hc (r : R) : IsClopen (basicOpen r : Set (PrimeSpectrum R)) := by
    refine ⟨?_, (basicOpen r).isOpen⟩
    rw [← localization_away_comap_range (Localization.Away r) r]
    apply isClosed_range_of_stableUnderSpecialization
    intro p q hpq hp
    have hm : IsMax p := PrimeSpectrum.isMax_iff.mpr
      (Ring.krullDimLE_zero_iff.mp inferInstance p.asIdeal p.isPrime)
    have he : p = q := le_antisymm ((le_iff_specializes p q).mpr hpq)
      (hm ((le_iff_specializes p q).mpr hpq))
    exact he ▸ hp
  have hle (p q : PrimeSpectrum R) : p.asIdeal ≤ q.asIdeal := by
    intro r hr
    by_contra hq
    have hall := (hc r).eq_univ ⟨q, hq⟩
    have hp : p ∈ (basicOpen r : Set (PrimeSpectrum R)) := by
      rw [hall]
      exact Set.mem_univ p
    exact hp hr
  exact ⟨fun p q => PrimeSpectrum.ext (le_antisymm (hle p q) (hle q p))⟩

end Q484.Geometry
