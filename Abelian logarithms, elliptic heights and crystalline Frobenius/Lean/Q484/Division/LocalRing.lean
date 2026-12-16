import Mathlib

namespace Q484.Division
open NumberField IsDedekindDomain

/-- Membership in the local ring at a finite place, with a denominator
outside its prime ideal. -/
theorem valuation_le_one_iff_denominator {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    v.valuation K x ≤ 1 ↔ ∃ u : 𝓞 K, u ∉ v.asIdeal ∧ ∃ y : 𝓞 K,
      algebraMap (𝓞 K) K u * x = algebraMap (𝓞 K) K y := by
  constructor
  · intro hx
    obtain ⟨y, u, h⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    exact ⟨u.val, u.property, y, (mul_comm _ _).trans h⟩
  rintro ⟨u, hu, y, h⟩
  have he := congrArg (v.valuation K) h
  rw [map_mul, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    (v.intValuation_eq_one_iff_mem_primeCompl u).mpr hu, one_mul] at he
  exact he.le.trans (v.intValuation_le_one y)

end Q484.Division
