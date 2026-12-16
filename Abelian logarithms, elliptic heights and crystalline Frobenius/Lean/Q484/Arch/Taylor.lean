import Mathlib

namespace Q484.Arch

/- Section 3.1, lines 866–868. The polynomial in the variable w is the
   truncation of exp (z*w) through degree M-1. -/
theorem expTaylor_coeff_sum (z : ℂ) (M : ℕ) :
    (∑ k ∈ Finset.range M, ‖z ^ k / (k.factorial : ℂ)‖) ≤ Real.exp ‖z‖ := by
  simpa only [norm_div, norm_pow, Complex.norm_natCast] using
    Real.sum_le_exp_of_nonneg (norm_nonneg z) M

theorem expTaylor_error (z : ℂ) (M : ℕ) (h : 8 * ‖z‖ ≤ (M : ℝ)) :
    ‖Complex.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℂ)‖ ≤
      (1 / 2 : ℝ) ^ M * 2 := by
  have hr : ‖z‖ / (M.succ : ℝ) ≤ 1 / 2 := by
    rw [Nat.cast_succ, div_le_iff₀ (by positivity : 0 < (M : ℝ) + 1)]
    linarith [norm_nonneg z]
  refine (Complex.exp_bound' hr).trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
  have he : Real.exp (8 * ‖z‖) ≤ (4 : ℝ) ^ M := by
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [← mul_one (M : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) M
  calc
    ‖z‖ ^ M / (M.factorial : ℝ) =
        ((8 * ‖z‖) ^ M / (M.factorial : ℝ)) / 8 ^ M := by
          rw [mul_pow, div_right_comm, mul_div_cancel_left₀ _ (by positivity : (8 : ℝ) ^ M ≠ 0)]
    _ ≤ (4 : ℝ) ^ M / 8 ^ M := by
          exact div_le_div_of_nonneg_right
            ((Real.pow_div_factorial_le_exp (8 * ‖z‖) (by positivity) M).trans he)
            (by positivity)
    _ = (1 / 2 : ℝ) ^ M := by rw [← div_pow]; norm_num

end Q484.Arch
