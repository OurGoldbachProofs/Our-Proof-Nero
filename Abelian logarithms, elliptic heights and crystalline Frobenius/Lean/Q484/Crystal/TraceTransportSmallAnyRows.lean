import Q484.Crystal.TraceTransportAffineRows
import Q484.Crystal.TraceTransportSmallAction

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] {A W : WeierstrassCurve.Affine R} {ε : R}

set_option maxHeartbeats 4500000 in
theorem trace_small_any_rows [A.IsElliptic] [W.IsElliptic] (P : TraceSmallAction ε A W)
    (i : TraceFrobU (Ideal.span {ε}) A W 1) :
    ∃ a b : A.CoordinateRing,
      pdPull (P.cover.left.f i) (traceAffineOmega W) -
        (P.matrix 0 0 • traceAffineOmega A +
         P.matrix 0 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing a ∧
      pdPull (P.cover.left.f i) ((-traceFrobX W) • traceAffineOmega W) -
        (P.matrix 1 0 • traceAffineOmega A +
         P.matrix 1 1 • ((-traceFrobX A) • traceAffineOmega A)) = D R A.CoordinateRing b := by
  have e : traceAffineRows A W P.cover i P.stop = P.matrix := by
    unfold traceAffineRows traceAffineCoords
    rw [P.cover.homology_independent P.start P.stop i P.stop] <;> rfl
  rw [← e]
  exact trace_transport_affine_rows_pull A W P.cover i P.stop (P.real.1 i)

end Q484.Crystal

