import Mathlib

namespace Q484.Readout

theorem power_log_budget (q t d : ℕ) (hd : 0 < d) (D N M : ℝ)
    (hN : 0 < N) (hM : 0 < M) (h : M ≤ (2 : ℝ) ^ (q*d) * N ^ t) :
    Real.logb 2 (d : ℝ) + (D + Real.logb 2 M) / d ≤
      Real.logb 2 (d : ℝ) + D / d + q + t * (Real.logb 2 N / d) := by
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hM h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    show Real.logb 2 2 = 1 by exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at hlog
  push_cast at hlog
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp
  nlinarith

end Q484.Readout

