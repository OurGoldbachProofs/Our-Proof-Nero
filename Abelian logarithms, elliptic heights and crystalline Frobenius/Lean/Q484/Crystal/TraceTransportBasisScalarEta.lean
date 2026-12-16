import Q484.Crystal.TraceTransportScalarDifferential
import Q484.Crystal.TraceTransportBasisEta
import Q484.Crystal.TraceTransportScalarSpec

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {W : WeierstrassCurve.Affine R}

local notation "W₁" => W.map (algebraMap R S)
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "U₁" => WeierstrassCurve.Affine.CoordinateRing W₁
local notation "V₁" => pdInfinityRing W₁
local notation "T₁" => pdAffineIntersection W₁

set_option maxHeartbeats 2600000 in
theorem trace_transport_basis_scalar_eta (f : TraceCurveScalar W S)
    (ω : KaehlerDifferential R U) (v : KaehlerDifferential R V) (ω' : KaehlerDifferential S U₁) (v' : KaehlerDifferential S V₁)
    (hω : traceScalarDifferentialOfMap S f.affine ω = ω')
    (hv : traceScalarDifferentialOfMap S f.infinity v = v') :
    traceScalarDifferentialOfMap S f.affine ((-traceFrobX W) • ω) =
      (-traceFrobX W₁) • ω' ∧
    traceScalarDifferentialOfMap S f.infinity
      (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W) • v) =
      traceEtaCoeff ((W₁).map (algebraMap S V₁)) (traceFrobT W₁) (traceFrobZ W₁) • v' ∧
    f.both (-((pdLocX W T)^2 * pdInfZ W T)) = -((pdLocX W₁ T₁)^2 * pdInfZ W₁ T₁) := by
  refine ⟨?_,?_,?_⟩
  · rw [traceScalarDifferentialOfMap_smul, map_neg, f.x, hω]
  · rw [traceScalarDifferentialOfMap_smul, hv]
    simp only [traceEtaCoeff, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply R S V₁, f.t, f.z]
  · have hx : f.both (pdLocX W T) = pdLocX W₁ T₁ :=
      (f.left (traceFrobX W)).trans (congrArg (algebraMap U₁ T₁) f.x)
    have hz : f.both (pdInfZ W T) = pdInfZ W₁ T₁ :=
      (f.right (traceFrobZ W)).trans (congrArg (traceTransportOverlapMap W₁) f.z)
    rw [map_neg,map_mul,map_pow,hx,hz]

end Q484.Crystal

