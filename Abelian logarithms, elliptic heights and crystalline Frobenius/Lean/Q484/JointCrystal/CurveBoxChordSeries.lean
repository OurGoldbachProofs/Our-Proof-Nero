import Q484.JointCrystal.CurveBoxChordField

namespace Q484.JointCrystal
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 3000000

theorem curveBoxChordSeries (x X y Y z Z g₂ g₃ m : K)
    (q r s a b l : PowerSeries K)
    (hx : X^2 = 4*x^3 - g₂*x - g₃) (hy : Y^2 = 4*y^3 - g₂*y - g₃)
    (hxy : x ≠ y) (hm : Y-X = 2*m*(y-x))
    (hz : z = m^2-x-y) (hZ : Z = -X-2*m*(z-x))
    (hq : q ≠ 0) (hr : r ≠ 0) (hq₀ : constantCoeff q = 0)
    (he : q^3 = (4 - C g₂*q^2 - C g₃*q^3)*r^2)
    (hdq : derivative q*r = -q^2) (hdr : 2*q^2*derivative r = -(12 - C g₂*q^2)*r^2)
    (hs : s*q = -(2*r))
    (ha : a*(1-C x*q) = -(1-C X*r)) (hb : b*(1-C y*q) = -(1-C Y*r))
    (hl : l*(1-C z*q) = -(1-C Z*r)) :
    s * derivative (-(s * C m + l)) =
      (derivative s + a + b - s * C m - l) * (-(s * C m + l)) := by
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
  have aux := curveBoxChordField (j (C x)) (j (C X)) (j (C y)) (j (C Y)) (j (C z)) (j (C Z))
    (j q) (j r) (j (C g₂)) (j (C g₃)) (j (C m)) (j s) (j a) (j b) (j l)
    (j (derivative s)) (j (derivative l)) (j (derivative q)) (j (derivative r))
    (by simpa [map_ofNat] using congrArg j (congrArg C hx)) (by simpa [map_ofNat] using congrArg j (congrArg C hy))
    (hi.ne (cj.ne hxy)) (by simpa [map_ofNat] using congrArg j (congrArg C hm))
    (by simpa [map_ofNat] using congrArg j (congrArg C hz)) (by simpa [map_ofNat] using congrArg j (congrArg C hZ))
    (by simpa using hi.ne hq) (by simpa using hi.ne hr)
    (by simpa using hi.ne (hn x)) (by simpa using hi.ne (hn y)) (by simpa using hi.ne (hn z))
    (by simpa [map_ofNat] using congrArg j he) (by simpa [map_ofNat] using congrArg j hdq)
    (by simpa [map_ofNat] using congrArg j hdr) (by simpa [map_ofNat] using congrArg j hs)
    (by simpa [map_ofNat] using congrArg j ha) (by simpa [map_ofNat] using congrArg j hb) (by simpa [map_ofNat] using congrArg j hl)
    (by simpa [map_ofNat] using congrArg j hds) (by simpa [map_ofNat] using congrArg j hdl)
  rw [map_neg,map_add,Derivation.leibniz,hc,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_comm s]
  apply hi
  simp only [map_neg,map_add,map_sub,map_mul]
  rw [mul_comm (j (C m)) (j (derivative s))]
  exact aux

end Q484.JointCrystal
