import Q484.CrystalFull.TransportRepresentatives
import Q484.CrystalFull.TransportCup

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "P" => traceTransportBasis W
local notation "l" => KaehlerDifferential.map R R U T
local notation "r" => KaehlerDifferential.map R R V T
set_option maxHeartbeats 5000000

theorem transport_raw_rows (δ : Derivation R T T)
    (hn : δ.liftKaehlerDifferential (l (P).ω.val.1.1) = 1)
    (a b : R × R) :
    transportRawPair P δ ((P).vector a) ((P).vector b) = a.1*b.2 - a.2*b.1 := by
  have reg : l (P).ω.val.1.1 - r (P).ω.val.1.2 - D R T (P).ω.val.2 = 0 :=
    (P).ω.property
  rw [(P).regular,map_zero,sub_zero] at reg
  have hn' : δ.liftKaehlerDifferential (r (P).ω.val.1.2) = 1 := by
    rw [← sub_eq_zero.mp reg,hn]
  obtain ⟨_,_,_,_,eta⟩ :=
    Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
  have ea : (P).η.val.1.1 = -traceFrobX W • (P).ω.val.1.1 :=
    congrArg (fun x => x.1.1) eta
  have eb : (P).η.val.1.2 =
      traceEtaCoeff (W.map (algebraMap R V)) (traceFrobT W) (traceFrobZ W) • (P).ω.val.1.2 :=
    congrArg (fun x => x.1.2) eta
  have h₁ : δ.liftKaehlerDifferential (l ((P).vector a).val.1.1) =
      algebraMap R T a.1 + a.2 • (-pdLocX W T) := by
    change δ.liftKaehlerDifferential (l (a.1 • (P).ω.val.1.1 + a.2 • (P).η.val.1.1)) = _
    rw [ea,← algebraMap_smul U a.1,← algebraMap_smul U a.2,smul_smul,← add_smul,
      map_smul l,← algebraMap_smul T,map_smul,hn,smul_eq_mul,mul_one,map_add,map_mul,
      map_neg,← IsScalarTower.algebraMap_apply R U T,← IsScalarTower.algebraMap_apply R U T,
      Algebra.smul_def]
  have h₂ : δ.liftKaehlerDifferential (r ((P).vector b).val.1.2) =
      algebraMap R T b.1 + b.2 • traceEtaCoeff (W.map (algebraMap R T)) (pdInfX W T) (pdInfZ W T) := by
    change δ.liftKaehlerDifferential (r (b.1 • (P).ω.val.1.2 + b.2 • (P).η.val.1.2)) = _
    rw [eb,← algebraMap_smul V b.1,← algebraMap_smul V b.2,smul_smul,← add_smul,
      map_smul r,← algebraMap_smul T,map_smul,hn',smul_eq_mul,mul_one]
    simp only [traceEtaCoeff,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      map_add,map_neg,map_sub,map_mul,map_pow,map_ofNat,map_one,
      ← IsScalarTower.algebraMap_apply R V T,Algebra.smul_def]
  have h₃ (x : R × R) : ((P).vector x).val.2 = x.2 • (P).η.val.2 := by
    change x.1 • (P).ω.val.2 + x.2 • (P).η.val.2 = _
    rw [(P).regular,smul_zero,zero_add]
  unfold transportRawPair
  rw [h₁,h₂,h₃,h₃]
  exact transport_cup_rows W a.1 a.2 b.1 b.2

end Q484.Crystal
