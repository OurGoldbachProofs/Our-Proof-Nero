import Q484.Crystal.TraceTransportBasisGap
import Q484.Crystal.TraceTransportBasisUDifferential
import Q484.Crystal.TraceTransportBasisVDifferential
import Q484.Crystal.TraceTransportBasisEtaClosed
import Q484.Crystal.TraceTransportBasisGlue
import Q484.Crystal.TraceTransportBasisOverlap
import Q484.Crystal.TraceTransportActionOverlap

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 4000000 in
theorem trace_transport_long_basis
    (gap : TraceCechGap R U V T (-((pdLocX W T)^2 * pdInfZ W T))) :
    ∃ P : TraceCechBasis R U V T,
      D R U (traceFrobX W) =
        (2*traceFrobY W+algebraMap R U W.a₁*traceFrobX W+algebraMap R U W.a₃) • P.ω.val.1.1 ∧
      D R U (traceFrobY W) =
        (3*(traceFrobX W)^2+2*algebraMap R U W.a₂*traceFrobX W+algebraMap R U W.a₄-
          algebraMap R U W.a₁*traceFrobY W) • P.ω.val.1.1 ∧
      D R V (traceFrobT W) =
        (-pdInfinityFz W (traceFrobT W) (traceFrobZ W)) • P.ω.val.1.2 ∧
      D R V (traceFrobZ W) = pdInfinityFx W (traceFrobT W) (traceFrobZ W) • P.ω.val.1.2 ∧
      P.η.val = (((-traceFrobX W) • P.ω.val.1.1,
        traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W) • P.ω.val.1.2),
        -((pdLocX W T)^2 * pdInfZ W T)) := by
  obtain ⟨ω,d,dx,dy,he,hbij⟩ := trace_basis_u_differential_deriv W
  obtain ⟨v,dt,dz,hv⟩ := trace_basis_v_differential W
  obtain ⟨ct,cz⟩ := trace_transport_overlap_coordinates W
  have reg := trace_transport_basis_glue W T ω v ct cz dx dy dt dz
  have closed := trace_transport_basis_eta_closed W ω v dx dy reg
  have h (a : U) : d.liftKaehlerDifferential (a • ω) = a := by
    rw [map_smul,he,smul_eq_mul,mul_one]
  have hu : Function.Bijective (fun a : U => a • ω) :=
    ⟨Function.LeftInverse.injective (f := fun a : U => a • ω)
       (g := d.liftKaehlerDifferential) h,
     fun a => ⟨d.liftKaehlerDifferential a,hbij.1 (h _)⟩⟩
  have ht := trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
  exact ⟨trace_cech_basis_of_gap ω v _ _ _ gap reg closed hu hv.2 ht,dx,dy,dt,dz,rfl⟩

end Q484.Crystal

