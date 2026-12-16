import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField

variable {F : Type*} [Field F] [NumberField F]

theorem groupRankNorm_single (l : FinitePlace F) (d : ℝ) (hd : 0 < d)
    (x : F) (b : ℝ) :
    (l x) ^ d⁻¹ ≤ (2 : ℝ) ^ b ↔ l x ≤ (2 : ℝ) ^ (b * d) := by
  rw [← Real.rpow_le_rpow_iff (NonnegHomClass.apply_nonneg l x)
    (by positivity : (0 : ℝ) ≤ 2 ^ (b * d)) (inv_pos.mpr hd),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc b d, mul_inv_cancel₀ hd.ne', mul_one]

/-- Conversion of the two alternatives in the finite-place correction bound. -/
theorem groupRankNorm (l : FinitePlace F) (d : ℝ) (hd : 0 < d)
    (x y z : F) (b : ℝ) :
    (l x) ^ d⁻¹ ≤ max ((l y) ^ d⁻¹)⁻¹ ((2 : ℝ) ^ b * ((l z) ^ d⁻¹)⁻¹) ↔
      l x ≤ max (l y)⁻¹ ((2 : ℝ) ^ (b * d) * (l z)⁻¹) := by
  have hx := NonnegHomClass.apply_nonneg l x
  have hy := NonnegHomClass.apply_nonneg l y
  have hz := NonnegHomClass.apply_nonneg l z
  rw [le_max_iff, le_max_iff]
  apply or_congr
  · rw [← Real.inv_rpow hy]
    exact Real.rpow_le_rpow_iff hx (inv_nonneg.mpr hy) (inv_pos.mpr hd)
  · rw [← Real.rpow_le_rpow_iff hx
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (b * d)) (inv_nonneg.mpr hz))
      (inv_pos.mpr hd), Real.mul_rpow (by positivity) (inv_nonneg.mpr hz),
      Real.inv_rpow hz, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc b d, mul_inv_cancel₀ hd.ne', mul_one]

end Q484.Local
