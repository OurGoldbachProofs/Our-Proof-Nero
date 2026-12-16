import Q484.Signed.CharacteristicFactors
import Q484.Signed.LocalLengthExact
import Q484.Signed.PoitouTate

namespace Q484.Signed
open UniqueFactorizationMonoid
open scoped ENat

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R]

/-- The integral characteristic generator specified by its local lengths
at the principal height-one primes. -/
def IsLocalCharacteristic (M : Type*) [AddCommGroup M] [Module R M] (a : R) : Prop :=
  a ≠ 0 ∧ ∀ (q : R), Irreducible q → ∀ (P : Ideal R) [P.IsPrime], P = Ideal.span {q} →
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl M) =
      ((normalizedFactors a).count (normalize q) : ℕ∞)

theorem characteristic_four_term {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (i : A →ₗ[R] B) (j : B →ₗ[R] C) (k : C →ₗ[R] D)
    (hi : Function.Injective i) (hij : Function.Exact i j)
    (hjk : Function.Exact j k) (hk : Function.Surjective k)
    {a b c d : R} (ha : IsLocalCharacteristic A a) (hb : IsLocalCharacteristic B b)
    (hc : IsLocalCharacteristic C c) (hd : IsLocalCharacteristic D d) :
    Associated (b * d) (c * a) := by
  obtain ⟨⟨hi',hij',hj'⟩,⟨hj'',hjk',hk'⟩⟩ := pt_image_sequences i j k hi hij hjk hk
  apply characteristic_associated_of_counts (mul_ne_zero hb.1 hd.1) (mul_ne_zero hc.1 ha.1)
  intro q hq
  by_cases hn : normalize q = q
  · let P := Ideal.span {q}
    letI : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
    have h₁ := localLength_add P.primeCompl i j.rangeRestrict hi' hij' hj'
    have h₂ := localLength_add P.primeCompl j.range.subtype k hj'' hjk' hk'
    have he : Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl B) +
        Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl D) =
        Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl C) +
        Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl A) := by
      rw [h₁,h₂]
      ac_rfl
    rw [ha.2 q hq P rfl, hb.2 q hq P rfl, hc.2 q hq P rfl, hd.2 q hq P rfl, hn] at he
    rw [normalizedFactors_mul hb.1 hd.1, normalizedFactors_mul hc.1 ha.1,
      Multiset.count_add, Multiset.count_add]
    exact_mod_cast he
  · have hzero (x : R) : q ∉ normalizedFactors x :=
      fun h => hn (normalize_normalized_factor q h)
    rw [Multiset.count_eq_zero.mpr (hzero _), Multiset.count_eq_zero.mpr (hzero _)]

end Q484.Signed

