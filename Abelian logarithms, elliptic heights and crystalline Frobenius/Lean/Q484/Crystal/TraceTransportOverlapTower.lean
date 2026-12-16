import Q484.Crystal.PDOverlapIso

namespace Q484.Crystal
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

def traceTransportOverlapMap : pdInfinityRing W →ₐ[R] pdAffineIntersection W :=
  (pdOverlapIso W).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdInfinityIntersection W))

def traceTransportOverlapAlgebra : Algebra (pdInfinityRing W) (pdAffineIntersection W) :=
  (traceTransportOverlapMap W).toRingHom.toAlgebra

theorem trace_transport_overlap_tower :
    letI := traceTransportOverlapAlgebra W
    IsScalarTower R (pdInfinityRing W) (pdAffineIntersection W) := by
  letI := traceTransportOverlapAlgebra W
  exact IsScalarTower.of_algebraMap_eq fun r => ((traceTransportOverlapMap W).commutes r).symm

theorem trace_transport_overlap_apply (a : pdInfinityRing W) :
    letI := traceTransportOverlapAlgebra W
    algebraMap (pdInfinityRing W) (pdAffineIntersection W) a =
      (pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) a) :=
  rfl

theorem trace_transport_overlap_coordinates :
    letI := traceTransportOverlapAlgebra W
    pdInfX W (pdAffineIntersection W) =
      pdLocX W (pdAffineIntersection W) * pdInfZ W (pdAffineIntersection W) ∧
    pdLocY W (pdAffineIntersection W) * pdInfZ W (pdAffineIntersection W) = 1 :=
  (pdOverlapIso_coordinates W).2.2

end
end Q484.Crystal
