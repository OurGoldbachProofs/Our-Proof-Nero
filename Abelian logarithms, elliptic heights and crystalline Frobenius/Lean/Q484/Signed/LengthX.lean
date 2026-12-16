import Q484.Signed.CharacteristicLength

namespace Q484.Signed
open PowerSeries UniqueFactorizationMonoid
open scoped ENat

variable {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (PowerSeries R)] [NormalizationMonoid (PowerSeries R)]
    [DecidableEq (PowerSeries R)] {M : Type*} [AddCommGroup M] [Module (PowerSeries R) M]
    {ξ : PowerSeries R}

theorem IsLocalCharacteristic.length_eq_order_X (h : IsLocalCharacteristic M ξ)
    {P : Ideal (PowerSeries R)} [P.IsPrime] (he : P = Ideal.span {X}) :
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl M) = ξ.order := by
  rw [h.2 X irreducible_X P he, order_eq_emultiplicity_X,
    emultiplicity_eq_count_normalizedFactors irreducible_X h.1]

theorem IsLocalCharacteristic.length_X {r : ℕ} (h : IsLocalCharacteristic M ξ)
    (ho : ξ.order = ↑r) {P : Ideal (PowerSeries R)} [P.IsPrime] (he : P = Ideal.span {X}) :
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl M) = (r : ℕ∞) :=
  (h.length_eq_order_X he).trans ho

end Q484.Signed
