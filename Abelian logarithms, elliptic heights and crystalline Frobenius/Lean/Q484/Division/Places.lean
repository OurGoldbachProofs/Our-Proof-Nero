import Mathlib

namespace Q484.Division

open NumberField IsDedekindDomain

variable {Base F : Type*} [Field Base] [Field F] [NumberField F]
  [Algebra Base F] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  (hplace : place ≠ ⊥) (v : ↥(primesOverFinset place (𝓞 F)))

include hplace

/-- Every finite place of the base has at least one prolongation. -/
theorem placesAbove_nonempty : (primesOverFinset place (𝓞 F)).Nonempty := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Ideal.primesOver place (𝓞 F)))
  exact ⟨w.val, (mem_primesOverFinset_iff hplace _).mpr w.property⟩

theorem placeAbove_liesOver : v.val.LiesOver place :=
  ((mem_primesOverFinset_iff hplace _).mp v.property).2

theorem placeAbove_maximal : v.val.IsMaximal := by
  have : v.val.IsPrime := ((mem_primesOverFinset_iff hplace _).mp v.property).1
  have : v.val.LiesOver place := placeAbove_liesOver hplace v
  exact Ideal.IsMaximal.of_liesOver_isMaximal v.val place

theorem placeAbove_ne_bot : v.val ≠ ⊥ := by
  have : v.val.IsMaximal := placeAbove_maximal hplace v
  exact NeZero.ne v.val

/-- The height-one prime associated to an index in the finite sum of places. -/
def vPrime : HeightOneSpectrum (𝓞 F) :=
  ⟨v.val, ((mem_primesOverFinset_iff hplace _).mp v.property).1,
    placeAbove_ne_bot hplace v⟩

theorem placeAbove_liesOver_int {p : ℕ}
    (hp : place.LiesOver (Ideal.span {(p : ℤ)})) :
    v.val.LiesOver (Ideal.span {(p : ℤ)}) := by
  have : v.val.LiesOver place := placeAbove_liesOver hplace v
  exact Ideal.LiesOver.trans v.val place _

theorem placeAbove_mem {p : ℕ} (hp : place.LiesOver (Ideal.span {(p : ℤ)})) :
    (p : 𝓞 F) ∈ v.val := by
  have := placeAbove_liesOver_int hplace v hp
  have hm := (Ideal.mem_of_liesOver v.val (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.mem_span_singleton_self _)
  rwa [map_natCast] at hm

end Q484.Division
