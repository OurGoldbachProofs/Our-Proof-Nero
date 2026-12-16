import Mathlib

namespace Q484.Local
open Filter Topology

/-- The support of a field-valued character varies continuously for
the Zariski topology whenever each regular function does. -/
theorem affineSupportContinuousAt {E R K : Type*} [TopologicalSpace E] [Zero E]
    [CommRing R] [Field K] [TopologicalSpace K] [T1Space K]
    (ev : E → R →+* K) (h : ∀ a, ContinuousAt (fun z => ev z a) 0) :
    ContinuousAt (fun z => PrimeSpectrum.comap (ev z) (⊥ : PrimeSpectrum K)) 0 := by
  rw [ContinuousAt, tendsto_def]
  intro U hU
  obtain ⟨V, hV, hv, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hU
  obtain ⟨a, rfl⟩ := hV
  have ha : ev 0 a ≠ 0 := by
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal] using hv
  have hn : ∀ᶠ z in 𝓝 (0 : E), ev z a ≠ 0 :=
    (h a).eventually (eventually_ne_nhds ha)
  apply Filter.mem_of_superset hn
  intro z hz
  apply sub
  simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal] using hz

end Q484.Local
