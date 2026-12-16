import Mathlib

namespace Q484.Criterion

/-- Section 13, removing the cost of interpolation of the tensor powers.
It suffices to use square powers and the elementary logarithm bound.
The constant D includes division by log 2. -/
theorem removeInterpolationCost (z base D : ℝ) (e : ℕ) (hD : 0 ≤ D)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * z ≤
      n * base + D * Real.log ((n : ℝ) * e + 1)) : z ≤ base := by
  by_contra! hz
  have hg := sub_pos.mpr hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D * ((e : ℝ) + 1) / (z - base))
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hn' : 0 < N := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn'
  have hb : (N : ℝ)^2 * e + 1 ≤ ((N : ℝ) * (e + 1))^2 := by
    have hl : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (show (0 : ℝ) ≤ e by positivity),
      mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg (e : ℝ))]
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlog' : Real.log ((N : ℝ)^2 * e + 1) ≤ 2 * (N * ((e : ℝ) + 1)) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < N * ((e : ℝ) + 1) by positivity)]
  have hh := h (N^2) (by positivity)
  push_cast at hh
  have hx := mul_lt_mul_of_pos_left ((div_lt_iff₀ hg).mp hN) hn
  linarith only [hh, hx, mul_le_mul_of_nonneg_left hlog' hD]

end Q484.Criterion
