import Q484.CrystalFull.TransportDerivation
import Q484.CrystalFull.TransportDlog

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

theorem transport_curve_log :
    ∃ δ : Derivation R T T,
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) = -3 ∧
      δ (traceTransportBasis W).η.val.2 =
        algebraMap U T (-traceFrobX W) -
        algebraMap V T (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W)) := by
  obtain ⟨ω,d,dx,dy,he,hbij⟩ := trace_basis_u_differential_deriv W
  obtain ⟨v,dt,dz,hv⟩ := trace_basis_v_differential W
  obtain ⟨ct,cz⟩ := trace_transport_overlap_coordinates W
  have reg := trace_transport_basis_glue W T ω v ct cz dx dy dt dz
  have hu : Function.Surjective (fun b : U => b • ω) := by
    intro a
    refine ⟨d.liftKaehlerDifferential a,hbij.1 ?_⟩
    rw [map_smul,he,smul_eq_mul,mul_one]
  obtain ⟨δ,hδ,left,right⟩ := transport_overlap_derivation
    (Submonoid.powers (traceFrobY W)) ω v d he hu hv.2 reg
  obtain ⟨_,_,_,_,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  have h : (traceTransportBasis W).η.val.2 = -((pdLocX W T)^2 * pdInfZ W T) :=
    congrArg Prod.snd eta
  have closed := trace_transport_basis_eta_closed W ω v dx dy reg
  have eq : δ (traceTransportBasis W).η.val.2 =
        algebraMap U T (-traceFrobX W) -
        algebraMap V T (traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W)) := by
    apply trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
    dsimp only
    rw [hδ,h,← closed,map_smul,map_smul,sub_smul,algebraMap_smul,algebraMap_smul,reg]
  refine ⟨δ,(traceTransportBasis W).transport_exact δ left right ⟨_,_,eq⟩,?_,eq⟩
  have hy : δ (pdLocY W T) = 3*(pdLocX W T)^2+2*algebraMap R T W.a₂*(pdLocX W T)+
        algebraMap R T W.a₄-algebraMap R T W.a₁*(pdLocY W T) := by
    apply trace_basis_overlap T (Submonoid.powers (traceFrobY W)) d ω he
    dsimp only
    rw [hδ]
    have hy := congrArg (KaehlerDifferential.map R R U T) dy
    rw [KaehlerDifferential.map_D,map_smul,← algebraMap_smul T] at hy
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← IsScalarTower.algebraMap_apply R U T] at hy
    exact hy
  rw [hy]
  exact transport_dlog_y W

end Q484.Crystal


