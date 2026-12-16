import Q484.Crystal.TraceTransportAffineRows
import Q484.Crystal.TraceTransportSmallAction

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] {A W : WeierstrassCurve.Affine R} {ε : R}

set_option maxHeartbeats 4500000 in
theorem trace_small_action_rows [A.IsElliptic] [W.IsElliptic] (P : TraceSmallAction ε A W) :
    ∃ a b : A.CoordinateRing,
      pdPull (P.cover.left.f P.start) (traceAffineOmega W) -
        (P.matrix 0 0 • traceAffineOmega A +
         P.matrix 0 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing a ∧
      pdPull (P.cover.left.f P.start) ((-traceFrobX W) • traceAffineOmega W) -
        (P.matrix 1 0 • traceAffineOmega A +
         P.matrix 1 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing b :=
  trace_transport_affine_rows_pull A W P.cover P.start P.stop (P.real.1 P.start)

end Q484.Crystal
