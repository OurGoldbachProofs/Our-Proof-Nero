import Mathlib

namespace Q484.Local

theorem discNumericTail (bitsMax d A J : ℕ) {H δ prec : ℝ} (hd : 0 < δ)
    (h : (bitsMax : ℝ) * Real.log 2 + d * Real.log (max 1 H) +
      J * Real.log (1 / δ) + 40 * prec * Real.log 2 ≤ ((A : ℝ) + 1) * Real.log 2) :
    (2 : ℝ)^bitsMax * (max 1 H)^d / δ^J * (1 / 2 : ℝ)^(A+1) ≤
      (2 : ℝ)^(-40 * prec) := by
  have hH : 0 < max 1 H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  simp only [Real.log_pow, one_div, Real.log_inv, Nat.cast_add, Nat.cast_one] at h ⊢
  linarith only [h]

end Q484.Local
