import Q484.CrystalFull.TransportDerivation
import Q484.CrystalFull.TransportCup

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

theorem transport_curve_exact :
    ∃ δ : Derivation R T T,
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      (∀ b : U, ∃ x : U, δ (algebraMap U T b) = algebraMap U T x) ∧
      (∀ c : V, ∃ y : V, δ (algebraMap V T c) = algebraMap V T y) ∧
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
  exact ⟨δ,(traceTransportBasis W).transport_exact δ left right ⟨_,_,eq⟩,left,right,eq⟩

end Q484.Crystal

