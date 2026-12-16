import Q484.Crystal.TraceTransportBasisEta
import Q484.Crystal.TraceTransportOverlapTower
import Q484.Crystal.TraceTransportFrobBasis

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 2500000 in
theorem trace_transport_basis_eta_closed (ω : KaehlerDifferential R U) (v : KaehlerDifferential R V)
    (dx : D R U (traceFrobX W) =
      (2*traceFrobY W+algebraMap R U W.a₁*traceFrobX W+algebraMap R U W.a₃) • ω)
    (dy : D R U (traceFrobY W) =
      (3*(traceFrobX W)^2+2*algebraMap R U W.a₂*traceFrobX W+algebraMap R U W.a₄-
        algebraMap R U W.a₁*traceFrobY W) • ω) :
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    KaehlerDifferential.map R R U T ω = KaehlerDifferential.map R R V T v →
    KaehlerDifferential.map R R U T ((-traceFrobX W) • ω) -
      KaehlerDifferential.map R R V T
        (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W) • v) =
      D R T (-((pdLocX W T)^2 * pdInfZ W T)) := by
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  intro regular
  have hx := congrArg (KaehlerDifferential.map R R U T) dx
  have hy := congrArg (KaehlerDifferential.map R R U T) dy
  rw [KaehlerDifferential.map_D, map_smul, ← algebraMap_smul T] at hx hy
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply R U T] at hx hy
  obtain ⟨ht,hz⟩ := trace_transport_overlap_coordinates W
  have e := trace_transport_basis_eta (W.map (algebraMap R T))
    (pdLocX W T) (pdLocY W T) (pdInfX W T) (pdInfZ W T)
    (KaehlerDifferential.map R R U T ω) (pdLocEquation W T) ht hz hx hy
  rw [map_smul, map_smul, ← algebraMap_smul T (-traceFrobX W),
    ← algebraMap_smul T (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W)), ← regular]
  simpa only [traceEtaCoeff, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_neg, map_sub, map_mul, map_pow, map_ofNat, map_one,
    ← IsScalarTower.algebraMap_apply R V T] using e

end Q484.Crystal


