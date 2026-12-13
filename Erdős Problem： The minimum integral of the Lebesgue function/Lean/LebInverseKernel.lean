import LebBase
noncomputable section
namespace Leb
abbrev Kd := kernel
def Kraw (d a u : ℝ) := (4*Kd d a u - Kd (2*d) a u)/3
def smoothFactor (h a : ℝ) := a^2 / Real.sqrt (a^2+100*h^2)
def Hd (h d a u : ℝ) := (smoothFactor h a*smoothFactor h u+d^2)/(2*(a^2+d^2)*(u^2+d^2))
def H (h d a u : ℝ) := (4*Hd h d a u - Hd h (2*d) a u)/3
variable {h d a u : ℝ}
theorem Kd_pos (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) : 0 < Kd d a u := by
  unfold Kd kernel
  positivity

theorem Kd_double_le (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) : Kd (2*d) a u ≤ Kd d a u := by
  unfold Kd kernel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← sub_nonneg]
  convert show 0 ≤ 6*d^2*(a*u*((a-u)^2+a*u+5*d^2)+4*d^4) by positivity using 1
  ring

theorem Kd_le_K (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) : Kd d a u ≤ Kraw d a u := by
  unfold Kraw
  linarith [Kd_double_le hd ha hu]

theorem Kd_upper (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Kd d a u ≤ 1/((a+d)*(u+d)) := by
  unfold Kd kernel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := mul_le_mul (show (a+d)^2 ≤ 2*(a^2+d^2) by nlinarith [sq_nonneg (a-d)])
    (show (u+d)^2 ≤ 2*(u^2+d^2) by nlinarith [sq_nonneg (u-d)]) (by positivity) (by positivity)
  linarith only [hb, sq_nonneg (d*(a-u)),sq_nonneg (2*(a*u+d^2)-(a+d)*(u+d))]

theorem K_le (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) : Kraw d a u ≤ 2/((a+d)*(u+d)) := by
  unfold Kraw
  rw [show 2/((a+d)*(u+d)) = 2*(1/((a+d)*(u+d))) by ring]
  linarith [Kd_upper hd ha hu, Kd_pos hd ha hu,Kd_pos (show 0 < 2*d by positivity) ha hu]

theorem Kd_lower (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    1/(2*((max a u)^2+d^2)) ≤ Kd d a u := by
  unfold Kd kernel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rcases le_total a u with l|l
  · rw [max_eq_right l]
    linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr l)) (show 0 ≤ u^2+d^2 by positivity)]
  · rw [max_eq_left l]
    linarith only [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr l)) (show 0 ≤ a^2+d^2 by positivity)]
#print axioms Kd_upper
end Leb
