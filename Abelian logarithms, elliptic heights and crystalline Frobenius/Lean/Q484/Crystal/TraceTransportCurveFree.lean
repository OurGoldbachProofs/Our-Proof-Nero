import Q484.Crystal.TraceTransportBasisU
import Q484.Crystal.TraceTransportBasisV
import Q484.Crystal.TraceTransportBasisIntersection
import Q484.Crystal.PDOverlapIso

namespace Q484.Crystal
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

theorem trace_transport_curve_free_u : Module.Free R W.CoordinateRing := by
  obtain ⟨e, _⟩ := trace_transport_basis_u W
  exact Module.Free.of_equiv e.symm

theorem trace_transport_curve_free_v : Module.Free R (pdInfinityRing W) := by
  obtain ⟨e, _⟩ := trace_transport_basis_v W
  exact Module.Free.of_equiv e.symm

theorem trace_transport_curve_free_t : Module.Free R (pdAffineIntersection W) := by
  obtain ⟨e, he⟩ := trace_transport_basis_u W
  obtain ⟨E, _⟩ := trace_transport_basis_intersection R (AdjoinRoot.root W.polynomial)
    (pdAffineIntersection W) e (trace_transport_basis_u_mul W e he)
  exact Module.Free.of_equiv E.symm

theorem trace_transport_curve_free_infinity_intersection :
    Module.Free R (pdInfinityIntersection W) := by
  letI := trace_transport_curve_free_t W
  exact Module.Free.of_equiv (pdOverlapIso W).toLinearEquiv

end Q484.Crystal
