import Q484.JointCrystal.CurveBoxSigmaJet
import Q484.JointCrystal.CurveBoxShiftProduct

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2800000

theorem curveBoxSigmaSlope (z Z g₂ g₃ : K) (q r s l : PowerSeries K)
    (hz : Z^2 = 4*z^3 - g₂*z - g₃)
    (hq : q ≠ 0) (hr : r ≠ 0) (hq₀ : constantCoeff q = 0)
    (he : q^3 = (4 - C g₂*q^2 - C g₃*q^3)*r^2)
    (hdq : derivative q*r = -q^2) (hdr : 2*q^2*derivative r = -(12 - C g₂*q^2)*r^2)
    (hs : s*q = -(2*r)) (hl : l*(1-C z*q) = -(1-C Z*r)) :
    q*(s*derivative l-l*derivative s+l^2-C z*s^2) = 2*s^2 := by
  have hc (t : K) : derivative (C t) = 0 := by
    exact PowerSeries.derivative_C
  have ho : derivative (1 : PowerSeries K) = 0 := by
    simp
  have hds : derivative s * q + s * derivative q = -(2 * derivative r) := by
    have h := congrArg derivative hs
    rw [show (2 : PowerSeries K) = 1+1 by norm_num,add_mul,one_mul,map_neg,map_add,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
    linear_combination h
  have hdl : derivative l * (1-C z*q) - l*C z*derivative q = C Z*derivative r := by
    have h := congrArg derivative hl
    simp only [map_neg,map_sub,Derivation.leibniz,smul_eq_mul,ho,hc] at h
    linear_combination h
  have hn (t : K) : 1-C t*q ≠ 0 := by
    intro h
    have hh := congrArg (constantCoeff (R := K)) h
    simp [hq₀] at hh
  let j := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
  have hi : Function.Injective j := IsFractionRing.injective _ _
  have cj : Function.Injective (C : K →+* PowerSeries K) := RingHom.injective _
  letI : CharZero (FractionRing (PowerSeries K)) := by
    constructor
    intro n m h
    apply Nat.cast_injective (R := K)
    apply cj
    apply hi
    simpa only [map_natCast] using h
  apply hi
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat]
  exact curveBoxSigmaJet (j (C z)) (j (C Z)) (j q) (j r) (j (C g₂)) (j (C g₃))
    (j s) (j l) (j (derivative s)) (j (derivative l)) (j (derivative q)) (j (derivative r))
    (by simpa [map_ofNat] using congrArg j (congrArg C hz))
    (by simpa using hi.ne hq) (by simpa using hi.ne hr) (by simpa using hi.ne (hn z))
    (by simpa [map_ofNat] using congrArg j he) (by simpa [map_ofNat] using congrArg j hdq)
    (by simpa [map_ofNat] using congrArg j hdr) (by simpa [map_ofNat] using congrArg j hs)
    (by simpa using congrArg j hl)
    (by simpa [map_ofNat] using congrArg j hds) (by simpa using congrArg j hdl)

end Q484.JointCrystal
