import Q484.JointCrystal.CurveBoxChordLog

namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 2500000

theorem curveBoxChordValue {u v s z Z l : K} (hu : u ≠ 0) (hv : v ≠ 0) (hz : u ≠ z)
    (hs : s * u⁻¹ = -(2 * v⁻¹)) (hl : l * (1 - z * u⁻¹) = -(1 - Z * v⁻¹)) :
    l = s * ((v-Z)/(2*(u-z))) := by
  have hw := sub_ne_zero.mpr hz
  have h : s = -(2*u/v) := by
    rw [← div_eq_mul_inv,div_eq_iff hu] at hs
    rw [hs]
    ring
  apply mul_right_cancel₀ (show 1-z*u⁻¹ ≠ 0 by
    rw [← div_eq_mul_inv,← div_self hu,← sub_div]; exact div_ne_zero hw hu)
  rw [hl,h]
  field_simp

theorem curveBoxChordJet {u v s z Z l W ds dl : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : u ≠ z) (hs : s * u⁻¹ = -(2 * v⁻¹)) (hl : l * (1 - z * u⁻¹) = -(1 - Z * v⁻¹))
    (hds : ds * u⁻¹ + s * (-(u⁻¹)^2 * v) = -(2 * (-(v⁻¹)^2 * W)))
    (hdl : dl * (1-z*u⁻¹) - l*z*(-(u⁻¹)^2 * v) = Z * (-(v⁻¹)^2 * W)) :
    dl = ds * ((v-Z)/(2*(u-z))) +
      s * ((W*(2*(u-z))-(v-Z)*(2*v))/(2*(u-z))^2) := by
  have hw := sub_ne_zero.mpr hz
  have hs' : s = -(2*u/v) := by
    rw [← div_eq_mul_inv,div_eq_iff hu] at hs
    rw [hs]
    ring
  have hl' := curveBoxChordValue hu hv hz hs hl
  have hd : ds = -2 + 2*u*W/v^2 := by
    rw [hs'] at hds
    apply mul_right_cancel₀ (inv_ne_zero hu)
    rw [show ds * u⁻¹ = -(2 * (-(v⁻¹)^2 * W)) - s * (-(u⁻¹)^2 * v) by
      rw [hs']; exact eq_sub_of_add_eq hds]
    rw [hs']
    field_simp
    ring
  apply mul_right_cancel₀ (show 1-z*u⁻¹ ≠ 0 by
    rw [← div_eq_mul_inv,← div_self hu,← sub_div]; exact div_ne_zero hw hu)
  rw [show dl * (1-z*u⁻¹) = Z * (-(v⁻¹)^2 * W) + l*z*(-(u⁻¹)^2 * v) from
    eq_add_of_sub_eq hdl,hl',hd,hs']
  field_simp
  ring

end Q484.JointCrystal
