import Mathlib

namespace Q484.Crystal

universe u

theorem trace_valuation_of_principal (S : Type*) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [IsLocalRing S]
    (h : (IsLocalRing.maximalIdeal S).IsPrincipal) : ValuationRing S :=
  ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 5 2).mp h

/-- Only the given localization needs a principal maximal ideal. -/
theorem trace_principal_local {L : Type*} {U : Type u}
    [Field L] [Field U] [Algebra L U]
    (R : Subalgebra L U) [IsNoetherianRing R] [IsFractionRing R U]
    (m : Ideal R) [m.IsPrime]
    (hprincipal : ∀ (S : Type u) [CommRing S] [Algebra R S]
      [IsLocalization.AtPrime S m] [IsLocalRing S] [IsDomain S],
      (IsLocalRing.maximalIdeal S).IsPrincipal) :
    ∃ V : ValuationSubring U, ∃ _ : Algebra R V, IsScalarTower R V U ∧
      IsLocalization.AtPrime V m := by
  let S := Localization.subalgebra.ofField U m.primeCompl m.primeCompl_le_nonZeroDivisors
  letI : IsLocalization.AtPrime S m :=
    Localization.subalgebra.isLocalization_ofField U m.primeCompl m.primeCompl_le_nonZeroDivisors
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing m.primeCompl S inferInstance
  letI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S m
  letI : ValuationRing S := trace_valuation_of_principal S (hprincipal S)
  let V : ValuationSubring U := .ofSubring S.toSubring fun x ↦ by
    simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger S x
  letI : Algebra R V := S.algebra'
  refine ⟨V, inferInstance, IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl), ?_⟩
  exact Localization.subalgebra.isLocalization_ofField U m.primeCompl
    m.primeCompl_le_nonZeroDivisors

end Q484.Crystal
