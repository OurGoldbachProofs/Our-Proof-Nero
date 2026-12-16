import Q484.CrystalFull.TransportResidue
import Q484.CrystalFull.TransportEta

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 4000000

theorem transport_self_eta :
    (traceTransportBasis W).transportResidue
      ((traceTransportBasis W).η.val.2 *
        (-(pdLocX W T) - traceEtaCoeff (W.map (algebraMap R T)) (pdInfX W T) (pdInfZ W T))) = 0 := by
  obtain ⟨dx,dy,dt,dz,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  have h : (traceTransportBasis W).η.val.2 = -((pdLocX W T)^2 * pdInfZ W T) :=
    congrArg Prod.snd eta
  obtain ⟨ht,hz⟩ := trace_transport_overlap_coordinates W
  rw [h,transport_eta_square (W.map (algebraMap R T)) _ (pdLocY W T) _ _
    (pdLocEquation W T) ht hz]
  have hb := (traceTransportBasis W).transport_residue_boundary
    (traceFrobY W + algebraMap R U W.a₁ * traceFrobX W + algebraMap R U W.a₃,
      -transportEtaCorrection (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W))
  simpa only [transportEtaCorrection, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_neg, map_sub, map_mul, map_pow, map_ofNat, map_one, sub_neg_eq_add,
    ← IsScalarTower.algebraMap_apply R V T, ← IsScalarTower.algebraMap_apply R U T] using hb

theorem transport_cup_rows (a b c d : R) :
    let h := (traceTransportBasis W).η.val.2
    let x := pdLocX W T
    let v := traceEtaCoeff (W.map (algebraMap R T)) (pdInfX W T) (pdInfZ W T)
    (traceTransportBasis W).transportResidue
      ((d • h) * (algebraMap R T a + b • (-x)) -
       (b • h) * (algebraMap R T c + d • v)) = a*d-b*c := by
  intro h x v
  have e : (d • h) * (algebraMap R T a + b • (-x)) -
       (b • h) * (algebraMap R T c + d • v) =
       (a*d-b*c) • h + (b*d) • (h * (-x - v)) := by
    simp only [Algebra.smul_def,map_sub,map_mul]
    ring
  rw [e,map_add,map_smul,map_smul]
  have hs : (traceTransportBasis W).transportResidue (h * (-x - v)) = 0 :=
    transport_self_eta W
  have hh : (traceTransportBasis W).transportResidue h = 1 :=
    (traceTransportBasis W).transport_residue_eta
  rw [hs,hh,smul_zero,add_zero,smul_eq_mul,mul_one]

end Q484.Crystal
