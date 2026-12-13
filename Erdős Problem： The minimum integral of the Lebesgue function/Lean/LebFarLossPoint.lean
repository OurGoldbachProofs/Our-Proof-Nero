import LebBase
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb.FarLoss

theorem sin_product (t s : ℝ) :
    w t * w s ≤ a (t-s)^2 + a (t+s)^2 := by
  have e : sin t * sin s = sin ((t+s)/2)^2 - sin ((t-s)/2)^2 := by
    have h := Real.sin_sq_add_cos_sq ((t+s)/2)
    have k := Real.sin_sq_add_cos_sq ((t-s)/2)
    calc
      _ = sin ((t+s)/2 + (t-s)/2) * sin ((t+s)/2 - (t-s)/2) := by
        rw [show (t+s)/2 + (t-s)/2 = t by ring,show (t+s)/2 - (t-s)/2 = s by ring]
      _ = _ := by
        rw [Real.sin_add,Real.sin_sub]
        linear_combination (sin ((t+s)/2))^2*k - (sin ((t-s)/2))^2*h
  unfold a w
  rw [← abs_mul,e,sq_abs,sq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (sin ((t+s)/2))],by nlinarith [sq_nonneg (sin ((t-s)/2))]⟩

theorem cancel {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (yu : y ≤ 1)
    (hd : 0 < d) (du : d ≤ 1) :
    (x^2+y^2) * d^2 ≤ 2 * (x^2+d^2) * (y+d) := by
  have h1 : x^2*d^2 ≤ x^2*d := mul_le_mul_of_nonneg_left
    (by nlinarith : d^2 ≤ d) (sq_nonneg _)
  have h2 : y^2*d^2 ≤ y*d^2 := mul_le_mul_of_nonneg_right
    (by nlinarith : y^2 ≤ y) (sq_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg x) hy,mul_nonneg (sq_nonneg x) hd.le,
    mul_nonneg (sq_nonneg d) hd.le,mul_nonneg (sq_nonneg d) hy]

theorem part {x y d b z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (yu : y ≤ 1)
    (hd : 0 < d) (du : d ≤ 1) (hb : 0 < b) (hz : z ≤ x^2+y^2) :
    z * (b^2 / ((x+b)*(x^2+d^2)*(y+d))) ≤ 2 * b^2 / d^2 * (1/(x+b)) := by
  rw [← mul_div_assoc,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = z * d^2 * (b^2*(x+b)) := by ring
    _ ≤ 2 * (x^2+d^2) * (y+d) * (b^2*(x+b)) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
        (cancel hx hy yu hd du)) (by positivity)
    _ = _ := by ring

#print axioms part
end Leb.FarLoss
