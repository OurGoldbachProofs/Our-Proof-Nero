import Mathlib

namespace Q484.Crystal

/-- Transfer the Dedekind property of the affine coordinate ring along the
chart equivalence returned by primeToPChartEquiv. -/
theorem trace_dedekind_equiv {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve.Affine L) [IsDedekindDomain V.CoordinateRing]
    (R : Subalgebra L U) (e : V.CoordinateRing ≃ₐ[L] R) :
    IsDedekindDomain R := by
  letI : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  letI : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  letI : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  exact (isDedekindDomain_iff R (FractionRing R)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance⟩

end Q484.Crystal
