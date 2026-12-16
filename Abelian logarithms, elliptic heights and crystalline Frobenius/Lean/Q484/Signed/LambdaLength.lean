import Q484.Signed.LambdaPrime
import Q484.Signed.CyclicLength
import Q484.Signed.CharacteristicLength

namespace Q484.Signed

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [NormalizationMonoid R] [DecidableEq R]
    {M : Type*} [AddCommGroup M] [Module R M] {a : R}

theorem IsLocalCharacteristic.iff_height_one :
    IsLocalCharacteristic M a ↔ a ≠ 0 ∧ ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl M) =
        Module.length (Localization P.primeCompl)
          (LocalizedModule P.primeCompl (R ⧸ Ideal.span {a})) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro P hp ht
    have hn : P ≠ ⊥ := by
      intro he
      have hz := (Ideal.height_eq_zero_iff_eq_bot (I := P)).mpr he
      exact one_ne_zero (ht.symm.trans hz)
    obtain ⟨q, hq, hprime⟩ := hp.exists_mem_prime_of_ne_bot hn
    have he := P.eq_span_singleton_of_height_eq_one ht hq hprime
    exact (h.2 q hprime.irreducible P he).trans
      (cyclic_length hprime.irreducible he h.1).symm
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro q hq P hp he
    have ht : P.height = 1 := he.symm ▸ lambdaHeight hq
    exact (h P ht).trans (cyclic_length hq he ha)

end Q484.Signed
