import Q484.CrystalFull.TransportCup

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

/-- The coordinate y has a triple pole. This calculation retains the factor
three, so that cancellation can take place over the complete base. -/
theorem transport_dlog_y :
    (traceTransportBasis W).transportResidue
      (pdInfZ W T * (3*(pdLocX W T)^2+2*algebraMap R T W.a₂*(pdLocX W T)+
        algebraMap R T W.a₄-algebraMap R T W.a₁*(pdLocY W T))) = -3 := by
  obtain ⟨_,_,_,_,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  have h : (traceTransportBasis W).η.val.2 = -((pdLocX W T)^2 * pdInfZ W T) :=
    congrArg Prod.snd eta
  obtain ⟨ht,hz⟩ := trace_transport_overlap_coordinates W
  have hb := (traceTransportBasis W).transport_residue_boundary
    (-algebraMap R U W.a₁,
      -(2*algebraMap R V W.a₂*traceFrobT W + algebraMap R V W.a₄*traceFrobZ W))
  have hr : (traceTransportBasis W).transportResidue
      (-algebraMap R T W.a₁ + (2*algebraMap R T W.a₂*(pdInfX W T) +
        algebraMap R T W.a₄*(pdInfZ W T))) = 0 := by
    simpa only [map_neg,map_add,map_mul,map_ofNat,sub_neg_eq_add,
      ← IsScalarTower.algebraMap_apply R V T,← IsScalarTower.algebraMap_apply R U T] using hb
  have e : pdInfZ W T * (3*(pdLocX W T)^2+2*algebraMap R T W.a₂*(pdLocX W T)+
        algebraMap R T W.a₄-algebraMap R T W.a₁*(pdLocY W T)) =
      (-3:R) • (traceTransportBasis W).η.val.2 +
      (-algebraMap R T W.a₁ + (2*algebraMap R T W.a₂*(pdInfX W T) +
        algebraMap R T W.a₄*(pdInfZ W T))) := by
    rw [h,ht,Algebra.smul_def,map_neg,map_ofNat]
    linear_combination -(algebraMap R T W.a₁) * hz
  rw [e,map_add,map_smul,hr,TraceCechBasis.transport_residue_eta,smul_eq_mul,mul_one,add_zero]

end Q484.Crystal
