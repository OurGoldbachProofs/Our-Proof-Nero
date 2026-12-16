import Mathlib

namespace Q484.Signed
open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [NormalizationMonoid R] [DecidableEq R] {a b c : R}

/-- Counts at irreducibles suffice to recover the characteristic element up to a unit. -/
theorem characteristic_associated_of_counts (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ q : R, Irreducible q →
      (normalizedFactors a).count q = (normalizedFactors b).count q) : Associated a b := by
  apply (associated_iff_normalizedFactors_eq_normalizedFactors ha hb).mpr
  apply Multiset.ext.mpr
  intro q
  by_cases hq : Irreducible q
  · exact h q hq
  have hn (x : R) : q ∉ normalizedFactors x :=
    fun hm => hq (irreducible_of_normalized_factor q hm)
  rw [Multiset.count_eq_zero.mpr (hn a), Multiset.count_eq_zero.mpr (hn b)]

/-- Additivity of the local exponents yields multiplicativity up to a unit. -/
theorem characteristic_associated_mul_of_counts (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∀ q : R, Irreducible q → (normalizedFactors a).count q =
      (normalizedFactors b).count q + (normalizedFactors c).count q) :
    Associated a (b * c) := by
  apply characteristic_associated_of_counts ha (mul_ne_zero hb hc)
  intro q hq
  rw [normalizedFactors_mul hb hc, Multiset.count_add]
  exact h q hq

end Q484.Signed
