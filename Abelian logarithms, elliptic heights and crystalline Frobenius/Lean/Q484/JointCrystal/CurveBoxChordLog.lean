import Mathlib

namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1800000

private theorem curveBoxChordPair (u v w r L m R : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hF : (r - L) * (r + L) = 4*u*v*w)
    (hR : R = 2*m*L + 2*(u*v + u*w + v*w)) :
    let a := (r - (L - 2*m*u)) / (2*u)
    let b := (r - (L - 2*m*v)) / (2*v)
    let l := (r - (-L + 2*m*w)) / (2*w)
    (a+b-m-l)*(m+l) = (R*(2*w) - (r - (-L + 2*m*w))*(2*r)) / (2*w)^2 := by
  intro a b l
  have ha : a * (r + L) = m * (r + L) + 2*v*w := by
    unfold a
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hu)]
    linear_combination hF
  have hb : b * (r + L) = m * (r + L) + 2*u*w := by
    unfold b
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hv)]
    linear_combination hF
  have hl : (m+l)*(2*w) = r+L := by
    unfold l
    rw [add_mul,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hw)]
    ring
  apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hw))).mpr
  rw [sq, ← mul_assoc, mul_assoc (a+b-m-l), hl, sub_mul, sub_mul (a+b) m, add_mul, ha, hb]
  rw [sub_mul _ (l * (r + L)), mul_right_comm l, show l * (2*w) = r - (-L + 2*m*w) by
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hw)]
  rw [hR]
  linear_combination hF

theorem curveBoxChordLog (x X y Y z Z q r g₂ g₃ m : K)
    (hx : X^2 = 4*x^3 - g₂*x - g₃)
    (hy : Y^2 = 4*y^3 - g₂*y - g₃)
    (hq : r^2 = 4*q^3 - g₂*q - g₃)
    (hxy : x ≠ y) (hm : Y-X = 2*m*(y-x))
    (hz : z = m^2-x-y) (hZ : Z = -X-2*m*(z-x))
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) :
    let a := (r-X)/(2*(q-x))
    let b := (r-Y)/(2*(q-y))
    let l := (r-Z)/(2*(q-z))
    (a+b-m-l)*(m+l) =
      ((6*q^2-g₂/2)*(2*(q-z))-(r-Z)*(2*r))/(2*(q-z))^2 := by
  have hy' : Y = X + 2*m*(y-x) := by linear_combination hm
  rw [hy'] at hy
  have hg : g₂ = 4*(x^2+x*y+y^2) - 4*m*X - 4*m^2*(y-x) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hx - hy
  let L := X + 2*m*(q-x)
  have hF : (r-L)*(r+L) = 4*(q-x)*(q-y)*(q-z) := by
    unfold L
    rw [hz]
    linear_combination hq - hx + (x-q)*hg
  have hR : 6*q^2-g₂/2 = 2*m*L + 2*((q-x)*(q-y)+(q-x)*(q-z)+(q-y)*(q-z)) := by
    unfold L
    rw [hz,hg]
    ring
  have h := curveBoxChordPair (q-x) (q-y) (q-z) r L m (6*q^2-g₂/2)
    (sub_ne_zero.mpr hqx) (sub_ne_zero.mpr hqy) (sub_ne_zero.mpr hqz) hF hR
  have h₁ : L - 2*m*(q-x) = X := by unfold L; ring
  have h₂ : L - 2*m*(q-y) = Y := by unfold L; rw [hy']; ring
  have h₃ : -L + 2*m*(q-z) = Z := by unfold L; rw [hZ]; ring
  simp only [h₁,h₂,h₃] at h
  exact h

end Q484.JointCrystal
