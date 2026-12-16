import Q484.Signed.CharacteristicLength
import Q484.Signed.LengthEquiv

namespace Q484.Signed

open UniqueFactorizationMonoid

variable {R A B : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] {a b : R}

theorem IsLocalCharacteristic.prod (ha : IsLocalCharacteristic A a)
    (hb : IsLocalCharacteristic B b) : IsLocalCharacteristic (A × B) (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  intro q hq P hp he
  have hi : Function.Injective (LinearMap.inl R A B) := by
    intro x y h
    exact congrArg Prod.fst h
  have hj : Function.Surjective (LinearMap.snd R A B) := fun y => ⟨(0, y), rfl⟩
  have hij : Function.Exact (LinearMap.inl R A B) (LinearMap.snd R A B) := by
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ z : A, (z, (0 : B)) = (x, y)
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg Prod.snd hz).symm
  rw [localLength_add P.primeCompl _ _ hi hij hj, ha.2 q hq P he, hb.2 q hq P he,
    normalizedFactors_mul ha.1 hb.1, Multiset.count_add, Nat.cast_add]

theorem IsLocalCharacteristic.of_equiv (e : A ≃ₗ[R] B)
    (hb : IsLocalCharacteristic B b) : IsLocalCharacteristic A b := by
  refine ⟨hb.1, ?_⟩
  intro q hq P hp he
  exact (localLength_equiv P.primeCompl e).trans (hb.2 q hq P he)

end Q484.Signed
