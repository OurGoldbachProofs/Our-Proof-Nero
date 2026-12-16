import Q484.Crystal.TraceTransportBasisGapLaurent
import Q484.Crystal.TraceTransportBasisGapUnit
import Q484.Crystal.TraceTransportBasisGapFraction
import Q484.Crystal.TraceTransportBasisU
import Q484.Crystal.TraceTransportBasisV
import Q484.Crystal.TraceTransportBasisIntersection
import Q484.Crystal.TraceTransportBasisRight
import Q484.Crystal.TraceTransportActionOverlap
import Q484.Crystal.TraceTransportFrobBasis

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 3000000 in
theorem trace_transport_curve_gap :
    TraceCechGap R U V T (-((pdLocX W T)^2 * pdInfZ W T)) := by
  obtain ⟨b,hb⟩ := trace_transport_basis_u W
  obtain ⟨c,hc⟩ := trace_transport_basis_v W
  obtain ⟨ct,cz⟩ := trace_transport_overlap_coordinates W
  obtain ⟨e,frac⟩ := trace_transport_basis_intersection_fraction R (traceFrobY W) T b
    (trace_transport_basis_mul (traceFrobX W) (traceFrobY W) b hb)
  refine trace_cech_gap_of_laurent _ b c e
    (trace_transport_basis_const (traceFrobX W) (traceFrobY W) b hb)
    (trace_transport_basis_const (traceFrobT W) (traceFrobZ W) c hc) ?_
    (trace_transport_basis_right (traceFrobX W) (traceFrobY W) (traceFrobT W)
      (traceFrobZ W) b c e hb hc ct cz frac)
    (trace_laurent_gap_fraction (traceFrobX W) (traceFrobY W) (pdInfZ W T) cz b e
      (trace_transport_basis_sq (traceFrobX W) (traceFrobY W) b hb) frac)
  intro a
  funext i
  apply Finsupp.ext
  intro j
  simpa using frac (algebraMap U T a) 0 a (by simp) i j

end Q484.Crystal
