import Mathlib

namespace Q484.ChartFull

theorem real_bad_count {R : ℝ} (hr : 4 ≤ R) (A : ℝ) {b n : ℕ}
    (h : b * ⌊R⌋₊ ^ (2 * ⌈A⌉₊) ≤ 2 * n) :
    (b:ℝ) ≤ 2 * (n:ℝ) * R^(-A) := by
  have hp : 1 ≤ R := by linarith
  have hR : 0 ≤ R := zero_le_one.trans hp
  have hs : R ≤ (⌊R⌋₊:ℝ)^2 := by
    have hq := Nat.lt_floor_add_one R
    nlinarith [sq_nonneg ((⌊R⌋₊:ℝ)-2)]
  rw [Real.rpow_neg hR, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) A)]
  have hu : R^A ≤ (⌊R⌋₊:ℝ)^(2 * ⌈A⌉₊) := by
    refine (Real.rpow_le_rpow_of_exponent_le hp (Nat.le_ceil A)).trans ?_
    rw [Real.rpow_natCast,pow_mul]
    exact pow_le_pow_left₀ hR hs _
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b)).trans ?_
  exact_mod_cast h

end Q484.ChartFull
