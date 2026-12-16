import Q484.JointCrystal.CurveBoxChordJet
namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2000000

theorem curveBoxChordField (x X y Y z Z q r g₂ g₃ m s a b l ds dl dq dr : K)
    (hx : X^2 = 4*x^3 - g₂*x - g₃) (hy : Y^2 = 4*y^3 - g₂*y - g₃)
    (hxy : x ≠ y) (hm : Y-X = 2*m*(y-x))
    (hz : z = m^2-x-y) (hZ : Z = -X-2*m*(z-x))
    (hq : q ≠ 0) (hr : r ≠ 0)
    (hqx : 1 - x*q ≠ 0) (hqy : 1 - y*q ≠ 0) (hqz : 1 - z*q ≠ 0)
    (he : q^3 = (4 - g₂*q^2 - g₃*q^3)*r^2)
    (hdq : dq*r = -q^2) (hdr : 2*q^2*dr = -(12 - g₂*q^2)*r^2)
    (hs : s*q = -(2*r))
    (ha : a*(1-x*q) = -(1-X*r)) (hb : b*(1-y*q) = -(1-Y*r))
    (hl : l*(1-z*q) = -(1-Z*r))
    (hds : ds*q + s*dq = -(2*dr))
    (hdl : dl*(1-z*q)-l*z*dq = Z*dr) :
    -(ds*m+dl)*s = (ds+a+b-s*m-l)*(-(s*m+l)) := by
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
  have va := curveBoxChordValue (z := x) (Z := X) (l := a) (inv_ne_zero hq) (inv_ne_zero hr) (hne x hqx) hs' (by simpa only [inv_inv] using ha)
  have vb := curveBoxChordValue (z := y) (Z := Y) (l := b) (inv_ne_zero hq) (inv_ne_zero hr) (hne y hqy) hs' (by simpa only [inv_inv] using hb)
  have vl := curveBoxChordValue (z := z) (Z := Z) (l := l) (inv_ne_zero hq) (inv_ne_zero hr) (hne z hqz) hs' (by simpa only [inv_inv] using hl)
  have hd := curveBoxChordJet (s := s) (Z := Z) (l := l) (ds := ds) (dl := dl)
    (W := 6*(q⁻¹)^2-g₂/2) (inv_ne_zero hq) (inv_ne_zero hr) (hne z hqz) hs'
    (by simpa only [inv_inv] using hl)
    (by rw [← hD,← hW,inv_inv]; exact hds)
    (by rw [← hD,← hW,inv_inv]; exact hdl)
  have logeq := curveBoxChordLog x X y Y z Z _ _ g₂ g₃ m hx hy hE hxy hm hz hZ
    (hne x hqx) (hne y hqy) (hne z hqz)
  dsimp only at logeq
  rw [hd,← logeq,va,vb,vl]
  ring

end Q484.JointCrystal

