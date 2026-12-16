import Mathlib

namespace Q484.Crystal

open Localization

/-- Realize the local ring inside the given fraction field. Working with
the localization subalgebra also allows the zero prime when R is a field. -/
theorem trace_dedekind {L U : Type*} [Field L] [Field U] [Algebra L U]
    (R : Subalgebra L U) [IsDedekindDomain R] [IsFractionRing R U]
    (m : Ideal R) [m.IsPrime] (_hm : m.IsMaximal) :
    ∃ V : ValuationSubring U, ∃ _ : Algebra R V, IsScalarTower R V U ∧
      IsLocalization.AtPrime V m := by
  let S := Localization.subalgebra.ofField U m.primeCompl m.primeCompl_le_nonZeroDivisors
  letI : IsDedekindDomain S := IsLocalization.AtPrime.isDedekindDomain R m S
  letI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S m
  let V : ValuationSubring U := .ofSubring S.toSubring fun x ↦ by
    simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger S x
  letI : Algebra R V := S.algebra'
  refine ⟨V, inferInstance, IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl), ?_⟩
  exact Localization.subalgebra.isLocalization_ofField U m.primeCompl
    m.primeCompl_le_nonZeroDivisors

end Q484.Crystal
