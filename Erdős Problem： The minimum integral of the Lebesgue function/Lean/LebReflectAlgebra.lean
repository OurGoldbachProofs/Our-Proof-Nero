import LebBase

namespace Leb

private theorem kernel_pair {d y z : ℝ} (hd : 0 < d) (hy : 0 < y) (hz : 0 < z) :
    2 * (z + y) * kernel d y z = y / (y^2 + d^2) + z / (z^2 + d^2) := by
  unfold kernel
  field_simp
  ring

private theorem weight_pair {d y : ℝ} (hd : 0 < d) (hy : 0 < y) :
    g d y / y = 1 / y - (4 * (y / (y^2 + d^2)) - y / (y^2 + (2*d)^2)) / 3 := by
  unfold g
  rw [show (2*d)^2 = 4*d^2 by ring]
  field_simp
  ring

theorem split_scalar {d y z : ℝ} (hd : 0 < d) (hy : 0 < y) (hz : 0 < z) :
    2 * |z^2-y^2| * (1 / (2*y*z) - (4*kernel d y z - kernel (2*d) y z)/3) =
    (g d y / y + g d z / z) * |z-y| := by
  have base : 2 * (z+y) * (1 / (2*y*z)) = 1 / y + 1 / z := by
    field_simp

  have split : 2 * (z+y) * (1 / (2*y*z) - (4*kernel d y z - kernel (2*d) y z)/3) =
      g d y / y + g d z / z := by
    rw [weight_pair hd hy, weight_pair hd hz]
    linear_combination base - 4/3 * kernel_pair hd hy hz +
      1/3 * kernel_pair (show 0 < 2*d by positivity) hy hz
  rw [show z^2-y^2 = (z+y)*(z-y) by ring, abs_mul, abs_of_pos (add_pos hz hy), ← split]
  ring

theorem a_cos (t s : ℝ) :
    |Real.cos t - Real.cos s| = 2 * a (t-s) * a (t+s) := by
  unfold a w
  rw [Real.cos_sub_cos]
  simp only [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  ring

private theorem sine_product (u v : ℝ) :
    Real.sin (u+v) * Real.sin (u-v) = Real.sin u ^ 2 - Real.sin v ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v -
    Real.sin v ^ 2 * Real.sin_sq_add_cos_sq u

theorem a_sin (t s : ℝ) :
    |Real.sin t| * |Real.sin s| = |a (t+s)^2-a (t-s)^2| := by
  unfold a w
  rw [← abs_mul, sq_abs, sq_abs, ← sine_product,
    show (t+s)/2 + (t-s)/2 = t by ring, show (t+s)/2 - (t-s)/2 = s by ring]

#print axioms split_scalar
#print axioms a_cos
#print axioms a_sin
end Leb
