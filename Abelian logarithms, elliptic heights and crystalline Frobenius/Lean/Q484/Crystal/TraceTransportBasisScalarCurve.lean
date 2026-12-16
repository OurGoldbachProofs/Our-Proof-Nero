import Q484.Crystal.TraceTransportBasisScalar
import Q484.Crystal.TraceTransportBasisScalarU
import Q484.Crystal.TraceTransportBasisScalarV
import Q484.Crystal.TraceTransportBasisScalarEta

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {W : WeierstrassCurve.Affine R} [W.IsElliptic]
local notation "W₁" => W.map (algebraMap R S)
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "U₁" => WeierstrassCurve.Affine.CoordinateRing W₁
local notation "V₁" => pdInfinityRing W₁
local notation "T₁" => pdAffineIntersection W₁

set_option maxHeartbeats 5000000 in
theorem trace_basis_scalar_curve (f : TraceCurveScalar W S)
    (P : TraceCechBasis R U V T) (Q : TraceCechBasis S U₁ V₁ T₁)
    (dx : D R U (traceFrobX W) =
      (2*traceFrobY W+algebraMap R U W.a₁*traceFrobX W+algebraMap R U W.a₃) • P.ω.val.1.1)
    (dy : D R U (traceFrobY W) =
      (3*(traceFrobX W)^2+2*algebraMap R U W.a₂*traceFrobX W+algebraMap R U W.a₄-
        algebraMap R U W.a₁*traceFrobY W) • P.ω.val.1.1)
    (dt : D R V (traceFrobT W) =
      (-pdInfinityFz W (traceFrobT W) (traceFrobZ W)) • P.ω.val.1.2)
    (dz : D R V (traceFrobZ W) = pdInfinityFx W (traceFrobT W) (traceFrobZ W) • P.ω.val.1.2)
    (eta : P.η.val = (((-traceFrobX W) • P.ω.val.1.1,
      traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W) • P.ω.val.1.2),
      -((pdLocX W T)^2 * pdInfZ W T)))
    (dx' : D S U₁ (traceFrobX W₁) =
      (2*traceFrobY W₁+algebraMap S U₁ (W₁).a₁*traceFrobX W₁+algebraMap S U₁ (W₁).a₃) • Q.ω.val.1.1)
    (dy' : D S U₁ (traceFrobY W₁) =
      (3*(traceFrobX W₁)^2+2*algebraMap S U₁ (W₁).a₂*traceFrobX W₁+algebraMap S U₁ (W₁).a₄-
        algebraMap S U₁ (W₁).a₁*traceFrobY W₁) • Q.ω.val.1.1)
    (dt' : D S V₁ (traceFrobT W₁) =
      (-pdInfinityFz W₁ (traceFrobT W₁) (traceFrobZ W₁)) • Q.ω.val.1.2)
    (dz' : D S V₁ (traceFrobZ W₁) = pdInfinityFx W₁ (traceFrobT W₁) (traceFrobZ W₁) • Q.ω.val.1.2)
    (eta' : Q.η.val = (((-traceFrobX W₁) • Q.ω.val.1.1,
      traceEtaCoeff ((W₁).map (algebraMap S V₁)) (traceFrobT W₁) (traceFrobZ W₁) • Q.ω.val.1.2),
      -((pdLocX W₁ T₁)^2 * pdInfZ W₁ T₁))) (p : R × R) :
    f.map (P.equiv p) = Q.equiv (algebraMap R S p.1, algebraMap R S p.2) := by
  have hx := trace_basis_scalar_u f _ _ dx dy dx' dy'
  have ht := trace_basis_scalar_v f _ _ dt dz dt' dz'
  refine trace_basis_scalar_maps P Q f.affine f.infinity f.both f.left f.right ?_ ?_ p
  · refine Prod.ext (Prod.ext hx ht) ?_
    change f.both P.ω.val.2 = Q.ω.val.2
    rw [P.regular, Q.regular, map_zero]
  · obtain ⟨hu,hv,hz⟩ := trace_transport_basis_scalar_eta f _ _ _ _ hx ht
    rw [eta,eta']
    exact Prod.ext (Prod.ext hu hv) hz

end Q484.Crystal
