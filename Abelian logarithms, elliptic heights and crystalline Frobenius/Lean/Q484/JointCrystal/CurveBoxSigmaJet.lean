import Q484.JointCrystal.CurveBoxChordJet

namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2200000

private theorem slopeRic {u v z Z g₂ g₃ : K} (hn : u ≠ z)
    (hu : v^2 = 4*u^3-g₂*u-g₃) (hz : Z^2 = 4*z^3-g₂*z-g₃) :
    ((6*u^2-g₂/2)*(2*(u-z))-(v-Z)*(2*v))/(2*(u-z))^2 =
      2*u+z-((v-Z)/(2*(u-z)))^2 := by
  have h := mul_ne_zero (show (2 : K) ≠ 0 by norm_num) (sub_ne_zero.mpr hn)
  rw [div_pow,div_eq_iff (pow_ne_zero 2 h),sub_mul (2*u+z),div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  linear_combination hz - hu

theorem curveBoxSigmaJet (z Z q r g₂ g₃ s l ds dl dq dr : K)
    (hz : Z^2 = 4*z^3 - g₂*z - g₃)
    (hq : q ≠ 0) (hr : r ≠ 0) (hqz : 1 - z*q ≠ 0)
    (he : q^3 = (4 - g₂*q^2 - g₃*q^3)*r^2)
    (hdq : dq*r = -q^2) (hdr : 2*q^2*dr = -(12 - g₂*q^2)*r^2)
    (hs : s*q = -(2*r)) (hl : l*(1-z*q) = -(1-Z*r))
    (hds : ds*q + s*dq = -(2*dr))
    (hdl : dl*(1-z*q)-l*z*dq = Z*dr) :
    q*(s*dl - l*ds + l^2 - z*s^2) = 2*s^2 := by
  have hne (t : K) (ht : 1-t*q ≠ 0) : q⁻¹ ≠ t := by
    intro h
    exact ht (by rw [← h,inv_mul_cancel₀ hq,sub_self])
  have hE : (r⁻¹)^2 = 4*(q⁻¹)^3 - g₂*q⁻¹ - g₃ := by
    field_simp
    linear_combination he
  have hD : dq = -(q⁻¹)⁻¹^2 * r⁻¹ := by
    rw [inv_inv,← div_eq_mul_inv]
    exact (eq_div_iff hr).mpr hdq
  have hW : dr = -(r⁻¹)⁻¹^2 * (6*(q⁻¹)^2-g₂/2) := by
    rw [inv_inv]
    field_simp
    linear_combination hdr
  have hs' : s * (q⁻¹)⁻¹ = -(2*(r⁻¹)⁻¹) := by simpa only [inv_inv] using hs
  have vl := curveBoxChordValue (z := z) (Z := Z) (l := l) (inv_ne_zero hq) (inv_ne_zero hr) (hne z hqz) hs' (by simpa only [inv_inv] using hl)
  have hd := curveBoxChordJet (s := s) (Z := Z) (l := l) (ds := ds) (dl := dl)
    (W := 6*(q⁻¹)^2-g₂/2) (inv_ne_zero hq) (inv_ne_zero hr) (hne z hqz) hs'
    (by simpa only [inv_inv] using hl)
    (by rw [← hD,← hW,inv_inv]; exact hds)
    (by rw [← hD,← hW,inv_inv]; exact hdl)
  rw [hd,slopeRic (hne z hqz) hE hz,vl]
  field_simp
  <;> ring

end Q484.JointCrystal
