import Q484.Signed.CharacteristicLength

namespace Q484.Signed
open UniqueFactorizationMonoid

theorem IsLocalCharacteristic.associated {R M : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    [AddCommGroup M] [Module R M] {a b : R}
    (ha : IsLocalCharacteristic M a) (hb : IsLocalCharacteristic M b) : Associated a b := by
  apply characteristic_associated_of_counts ha.1 hb.1
  intro q hq
  by_cases hn : normalize q = q
  · let P := Ideal.span {q}
    have : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
    have he := (ha.2 q hq P rfl).symm.trans (hb.2 q hq P rfl)
    rw [hn] at he
    exact_mod_cast he
  · have hz (x : R) : q ∉ normalizedFactors x :=
      fun h => hn (normalize_normalized_factor q h)
    rw [Multiset.count_eq_zero.mpr (hz _), Multiset.count_eq_zero.mpr (hz _)]

end Q484.Signed
