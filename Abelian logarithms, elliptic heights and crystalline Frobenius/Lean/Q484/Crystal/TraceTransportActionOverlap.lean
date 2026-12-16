import Q484.Crystal.TraceTransportOverlapLocalization
namespace Q484.Crystal
noncomputable section
universe u
variable {R : Type u} [CommRing R]
scoped instance traceActionInfinity (V : WeierstrassCurve.Affine R) :
    Algebra (pdInfinityRing V) (pdAffineIntersection V) := traceTransportOverlapAlgebra V

scoped instance traceActionTower (V : WeierstrassCurve.Affine R) :
    IsScalarTower R (pdInfinityRing V) (pdAffineIntersection V) := trace_transport_overlap_tower V

end
end Q484.Crystal
