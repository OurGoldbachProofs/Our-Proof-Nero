import Q484.Crystal.TraceTransportMatrixAction
import Q484.CrystalFull.TransportCup

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 4000000
noncomputable section

def transportCechPair (x y : (curveCech R U V T).homology) : R :=
  let a := (traceTransportBasis W).equiv.symm x
  let b := (traceTransportBasis W).equiv.symm y
  let h := (traceTransportBasis W).η.val.2
  let v := traceEtaCoeff (W.map (algebraMap R T)) (pdInfX W T) (pdInfZ W T)
  (traceTransportBasis W).transportResidue
    ((b.2 • h) * (algebraMap R T a.1 + a.2 • (-pdLocX W T)) -
     (a.2 • h) * (algebraMap R T b.1 + b.2 • v))

theorem transport_cech_pair_apply (x y : (curveCech R U V T).homology) :
    transportCechPair W x y =
      ((traceTransportBasis W).equiv.symm x).1 * ((traceTransportBasis W).equiv.symm y).2 -
      ((traceTransportBasis W).equiv.symm x).2 * ((traceTransportBasis W).equiv.symm y).1 :=
  transport_cup_rows W _ _ _ _

theorem transport_cech_pair_basis (x y : R × R) :
    transportCechPair W ((traceTransportBasis W).equiv x) ((traceTransportBasis W).equiv y) =
      x.1*y.2 - x.2*y.1 := by
  rw [transport_cech_pair_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem transport_cech_pair_pull {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    (P : TraceFrobAction g N W W q) (x y : (curveCech R U V T).homology) :
    transportCechPair W (P.cover.homologyMap P.start P.stop x)
      (P.cover.homologyMap P.start P.stop y) =
      P.matrix.det * transportCechPair W x y := by
  obtain ⟨a,rfl⟩ := (traceTransportBasis W).equiv.surjective x
  obtain ⟨b,rfl⟩ := (traceTransportBasis W).equiv.surjective y
  rw [transport_cech_pair_basis,transport_cech_pair_apply]
  change (P.coords a).1 * (P.coords b).2 - (P.coords a).2 * (P.coords b).1 =
    P.matrix.det * (a.1*b.2-a.2*b.1)
  rw [traceTransportRowMatrix_apply P.coords a,traceTransportRowMatrix_apply P.coords b]
  have e : P.matrix.det = (P.coords (1,0)).1 * (P.coords (0,1)).2 -
      (P.coords (1,0)).2 * (P.coords (0,1)).1 := by
    rw [Matrix.det_fin_two]
    rfl
  rw [e]
  ring

end
end Q484.Crystal



