import Q484.Crystal.TraceTransportSmallCover
import Q484.Crystal.TraceTransportSmallFamily
import Q484.Crystal.TraceTransportSmallDiff
import Q484.Crystal.TraceTransportSmallU
import Q484.Crystal.TraceTransportSmallV

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 6500000

theorem trace_transport_small_action (A W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (ε : R) (he : ε^2 = 0)
    (i : TraceFrobU (Ideal.span {ε}) A W 1) (j : TraceFrobV (Ideal.span {ε}) A W 1) :
    Nonempty (TraceSmallAction ε A W) := by
  obtain ⟨fU,fV,fT,hu,hv,lf,rf⟩ := trace_transport_small_family A W ε he
  obtain ⟨du,dv,dt⟩ := trace_transport_small_diff A W ε fU fV fT hu hv lf rf
  obtain ⟨P⟩ := trace_transport_small_cover W A ε he fU fV fT lf rf du dv dt
  refine ⟨⟨P.cover,?_,?_,trace_small_real ε P dt,i,j⟩⟩
  · rw [P.cover_left_f]
    exact hu
  · rw [P.cover_right_f]
    exact hv

theorem trace_transport_small_variation (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (v : R →+* DualNumber R) (hv : ∀ x, (v x).fst = x) :
    Nonempty (TraceSmallAction DualNumber.eps
      (A.map (algebraMap R (DualNumber R))) (A.map v)) :=
  trace_transport_small_action _ _ _ (by rw [sq,DualNumber.eps_mul_eps])
    (trace_transport_small_u_points A v hv).some (trace_transport_small_v_points A v hv).some

end Q484.Crystal
