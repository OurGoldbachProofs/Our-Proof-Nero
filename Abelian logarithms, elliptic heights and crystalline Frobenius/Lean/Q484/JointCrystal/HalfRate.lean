import Mathlib

namespace Q484.JointCrystal
open Real

theorem orbit_rate_half (m : ℕ) (hm : 4096 ≤ m) :
    6*(m:ℝ)+3+((m^4:ℕ):ℝ) + 3*(m:ℝ)^4 + log (1 + exp (2*(m:ℝ)^4)) ≤
      (((m/2)^5:ℕ):ℝ) * log 2 := by
  have h : (4096:ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m:ℝ) ≤ (m:ℝ)^4 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (m:ℝ)) (by decide : 1 ≤ (4:ℕ))
  have hlog : log (1 + exp (2*(m:ℝ)^4)) ≤ 1 + 2*(m:ℝ)^4 := by
    rw [log_le_iff_le_exp (by positivity), exp_add]
    have he := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*(m:ℝ)^4)
    nlinarith only [he, mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9] :
      2 ≤ exp 1) (exp_pos (2*(m:ℝ)^4)).le]
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hl
    linarith
  have hdiv : (2:ℝ)*m ≤ 5*((m/2 : ℕ):ℝ) := by
    exact_mod_cast (show 2*m ≤ 5*(m/2) from by omega)
  have h5 := pow_le_pow_left₀ (by positivity) hdiv 5
  rw [Nat.cast_pow,Nat.cast_pow]
  nlinarith only [hlog, hpow, h, h5,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^4),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((m/2 : ℕ):ℝ)^5)]

end Q484.JointCrystal
