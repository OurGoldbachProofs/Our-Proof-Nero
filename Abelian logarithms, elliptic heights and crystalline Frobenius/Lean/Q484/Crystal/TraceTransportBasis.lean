import Q484.Crystal.TraceTransportLongBasis
import Q484.Crystal.TraceTransportCurveGap
import Q484.Crystal.TraceTransportBasisScalarCurve
import Q484.Crystal.TraceTransportCanonical

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]

noncomputable def traceTransportBasis :
    TraceCechBasis R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) :=
  Classical.choose (trace_transport_long_basis W (trace_transport_curve_gap W))

set_option maxHeartbeats 5000000 in
theorem trace_transport_basis_scalar (S : Type u) [CommRing S] [Algebra R S] (x : R × R) :
    (traceCurveExtension W S).map ((traceTransportBasis W).equiv x) =
      (traceTransportBasis (W.map (algebraMap R S))).equiv
        (algebraMap R S x.1,algebraMap R S x.2) := by
  obtain ⟨dx,dy,dt,dz,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  obtain ⟨dx',dy',dt',dz',eta'⟩ :=
    Classical.choose_spec (trace_transport_long_basis (W.map (algebraMap R S))
      (trace_transport_curve_gap _))
  exact trace_basis_scalar_curve (traceCurveExtension W S) (traceTransportBasis W)
    (traceTransportBasis (W.map (algebraMap R S))) dx dy dt dz eta dx' dy' dt' dz' eta' x

end Q484.Crystal
