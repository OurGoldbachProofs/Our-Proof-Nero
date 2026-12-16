import Mathlib

namespace Q484.Division

open NumberField

/-- Choose a single nonzero denominator on a nonempty open of the base. -/
theorem basic_open_inside {K : Type*} [Field K] [NumberField K]
    (U : TopologicalSpace.Opens (PrimeSpectrum (𝓞 K)))
    (hU : (U : Set (PrimeSpectrum (𝓞 K))).Nonempty) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ v : Ideal (𝓞 K), ∀ hv : v.IsPrime,
      a ∉ v → (⟨v, hv⟩ : PrimeSpectrum (𝓞 K)) ∈ U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, hV, hv, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (U.isOpen.mem_nhds hx)
  obtain ⟨a, rfl⟩ := hV
  change a ∉ x.asIdeal at hv
  refine ⟨a, ?_, ?_⟩
  · intro he
    exact hv (he ▸ x.asIdeal.zero_mem)
  · intro v hp ha
    exact sub (show (⟨v, hp⟩ : PrimeSpectrum (𝓞 K)) ∈ PrimeSpectrum.basicOpen a from ha)

end Q484.Division
