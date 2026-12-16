import Q484.Readout.Truncate

namespace Q484.Readout
open Polynomial Finset

/-- The omitted Laurent terms have exponent strictly below -m.
When r ≤ m the omitted range is empty. -/
theorem truncateAt_tail (r m : ℕ) (P : Polynomial ℂ) :
    ‖truncateAt r m P - P.eval 2 / 2^r‖ ≤
      (∑ i ∈ range (r-m), ‖P.coeff i‖) / (2 : ℝ)^m := by
  rw [truncateAt_apply, ← sub_div, sub_right_comm, sub_self, zero_sub,
    norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [norm_mul, norm_pow, Complex.norm_ofNat, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
    (norm_nonneg _)

end Q484.Readout
