import Mathlib

namespace Q484.PositiveSection

/-- Explicit coefficient budget for a letter with weight R^w. -/
theorem letterBits {R : ℝ} (hR : 1 ≤ R) (D k w : ℕ) :
    ((D : ℝ) + 1)^k * (R^w)^D ≤ (2 : ℝ)^(D * (k + w * ⌈Real.logb 2 R⌉₊)) := by
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpow : R ≤ (2 : ℝ)^⌈Real.logb 2 R⌉₊ := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_ceil (Real.logb 2 R))
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) hr] at h
    exact h
  have hd : (D : ℝ) + 1 ≤ (2 : ℝ)^D := by
    induction D with
    | zero => norm_num
    | succ d ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) d]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hd k)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hr.le hpow w) D)
    (by positivity) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => (2 : ℝ)^n) (by ring))

end Q484.PositiveSection
