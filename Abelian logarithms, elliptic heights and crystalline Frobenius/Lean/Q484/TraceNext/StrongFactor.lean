import Mathlib

namespace Q484.TraceNext

/-- Pay for the direction change before the product estimate. -/
theorem factorTransfer {R Q E x y z err : ℝ} (hr : 2 ≤ R) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x+y+z)*(2:ℝ)^(Q*R^(E+3)) ≤ err) :
    ((2:ℝ)^(Q*R^E)*(x+y)+z)*(2:ℝ)^(Q*R^(E+2)) ≤ err := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have hE : R^E ≤ R^(E+2) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hsum : Q*R^E + Q*R^(E+2) ≤ Q*R^(E+3) := by
    rw [← mul_add, show E+3 = (E+2)+1 by ring, Real.rpow_add hr0 (E+2) 1, Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith only [hE, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ R^(E+2))]
  have hB : 1 ≤ (2:ℝ)^(Q*R^E) := Real.one_le_rpow h2 (by positivity)
  refine le_trans ?_ h
  calc
    _ ≤ ((2:ℝ)^(Q*R^E)*(x+y)+(2:ℝ)^(Q*R^E)*z)*(2:ℝ)^(Q*R^(E+2)) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_left hz hB)) (by positivity)
    _ = (x+y+z)*(2:ℝ)^(Q*R^E+Q*R^(E+2)) := by
      rw [← mul_add, mul_comm _ (x+y+z), mul_assoc, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2 hsum) (by positivity)

end Q484.TraceNext
