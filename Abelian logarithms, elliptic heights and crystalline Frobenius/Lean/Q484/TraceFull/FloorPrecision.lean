import Q484.Scales.PaperDefs

namespace Q484.TraceFull
open Q484.Scales

/-- Replace a real scale by its integer lower approximation. The weight
loses at most a factor two and the precision costs one power of R. -/
theorem floorPrecision {D : ℝ} {d : ℕ} (m : ℕ) {α R : ℝ} (E : ℝ)
    (hd : 1 ≤ (d:ℝ)) (hl : (d:ℝ) ≤ D) (hu : D ≤ 2*(d:ℝ))
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 8 ≤ R) :
    (d:ℝ)^(-α)/2 ≤ D^(-α) ∧ precision α m d ≤ (m:ℝ)*D^(2*α) ∧
      (m:ℝ)*D^(2*α)*R^E ≤ precision α m d * R^(E+1) := by
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd
  have hD : 0 < D := hd0.trans_le hl
  have hR : 0 < R := by linarith
  have growth (a c : ℝ) (ha0 : 0 ≤ a) (hac : a ≤ c) :
      D^a ≤ (2:ℝ)^c * (d:ℝ)^a := by
    refine (Real.rpow_le_rpow hD.le hu ha0).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd0.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hac) (by positivity)
  refine ⟨?_, mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0.le hl (by positivity))
    (Nat.cast_nonneg m), ?_⟩
  · have h := growth α 1 ha.le ha1
    rw [Real.rpow_one] at h
    rw [Real.rpow_neg hd0.le, Real.rpow_neg hD.le, ← one_div, ← one_div, div_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [h])
  · have h := growth (2*α) 2 (by positivity) (by linarith)
    rw [Real.rpow_two] at h
    have hb := h.trans (mul_le_mul_of_nonneg_right
      (by linarith : (2:ℝ)^2 ≤ R) (by positivity))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))
      (by positivity : 0 ≤ R^E)).trans ?_
    rw [Real.rpow_add hR,Real.rpow_one,precision]
    exact le_of_eq (by ring)

end Q484.TraceFull

