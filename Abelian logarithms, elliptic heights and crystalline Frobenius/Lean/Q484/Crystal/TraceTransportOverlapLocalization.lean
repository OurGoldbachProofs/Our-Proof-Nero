import Q484.Crystal.TraceTransportOverlapTower

namespace Q484.Crystal
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

theorem trace_transport_overlap_localization :
    letI := traceTransportOverlapAlgebra W
    IsLocalization.Away (AdjoinRoot.root (pdInfinityPolynomial W)) (pdAffineIntersection W) := by
  letI := traceTransportOverlapAlgebra W
  let e : pdInfinityIntersection W ≃ₐ[pdInfinityRing W] pdAffineIntersection W :=
    { (pdOverlapIso W).symm.toRingEquiv with
      commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (AdjoinRoot.root (pdInfinityPolynomial W))) e

end Q484.Crystal
