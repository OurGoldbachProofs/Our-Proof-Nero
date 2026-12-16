import Q484.Crystal.TraceTransportAffineDelta
import Q484.Crystal.TraceTransportAffineDegree
import Q484.Crystal.TraceTransportAffineDerivative
import Q484.Crystal.TraceTransportAffineExpansion

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {S : Type*} [CommRing S] [Algebra ℚ S]
set_option maxHeartbeats 2500000

theorem trace_transport_affine_independent (W : WeierstrassCurve.Affine S) [W.IsElliptic]
    (u v : S) (z : W.CoordinateRing)
    (h : u • traceAffineOmega W + v • ((-traceFrobX W) • traceAffineOmega W) =
      D S W.CoordinateRing z) : u = 0 ∧ v = 0 := by
  obtain ⟨δ,hw,hx,hy,he⟩ := trace_transport_affine_delta W
  obtain ⟨P,Q,rfl⟩ := trace_transport_affine_expansion W z
  have e := congrArg δ.liftKaehlerDifferential h
  rw [← algebraMap_smul W.CoordinateRing u,← algebraMap_smul W.CoordinateRing v,
    map_add,map_smul,map_smul,map_smul,hw,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,δ.liftKaehlerDifferential_comp_D,
    trace_transport_affine_derivative δ _ _ _ _ _ hx hy he P Q] at e
  let L : S[X] := (6*X^2+C W.b₂*X+C W.b₄)*Q +
    (4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)*derivative Q
  have de := trace_transport_affine_detect W (L - (C u+C (-v)*X)) (derivative P)
  have hl : L = C u+C (-v)*X := by
    apply sub_eq_zero.mp
    refine (de ?_).1
    rw [map_sub,map_add (aeval (traceFrobX W)) (C u) (C (-v)*X),map_mul (aeval (traceFrobX W)) (C (-v)) X,aeval_C,aeval_C,aeval_X,map_neg]
    unfold L
    linear_combination -e
  have hh := trace_transport_affine_degree Q W.b₂ W.b₄ W.b₂ (2*W.b₄) W.b₆ u (-v)
    (by rw [map_mul,map_ofNat]; exact hl)
  exact ⟨hh.1,neg_eq_zero.mp hh.2⟩

end Q484.Crystal

