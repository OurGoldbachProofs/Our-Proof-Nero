import Mathlib

namespace Q484.Smooth

theorem globalShiftDecay (n M : ℕ) (H P : ℝ) (hH : 0 ≤ H)
    (h : (2 * H + 2) * (n : ℝ) + 3 * P ≤ ((M / 4 : ℕ) : ℝ)) :
    let ε := (1 / 2 : ℝ) ^ (M / 4)
    (n : ℝ) * ε * (Real.exp H + ε) ^ (n - 1) ≤ (2 : ℝ) ^ (-3 * P) := by
  intro ε
  have ht : (0 : ℝ) < 2 := by norm_num
  have hl := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log ht] at hl
  have he : Real.exp H ≤ (2 : ℝ) ^ (2 * H) := by
    rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]
    nlinarith [mul_nonneg hH (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hε : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε0 : 0 ≤ ε := by unfold ε; positivity
  have he1 : 1 ≤ Real.exp H := Real.one_le_exp_iff.mpr hH
  have hb : Real.exp H + ε ≤ (2 : ℝ) ^ (2 * H + 1) := by
    rw [Real.rpow_add ht, Real.rpow_one]
    linarith
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hpow : (Real.exp H + ε) ^ (n - 1) ≤ (2 : ℝ) ^ ((2 * H + 1) * (n : ℝ)) := by
    rw [Real.rpow_mul ht.le, Real.rpow_natCast]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ Real.exp H + ε)
      (Nat.sub_le n 1)).trans (pow_le_pow_left₀ (by positivity) hb n)
  have hεeq : ε = (2 : ℝ) ^ (-((M / 4 : ℕ) : ℝ)) := by
    unfold ε
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, one_div, inv_pow]
  calc
    _ ≤ (2 : ℝ) ^ (n : ℝ) * ε * (2 : ℝ) ^ ((2 * H + 1) * (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn hε0) hpow (by positivity) (by positivity)
    _ ≤ _ := by
      rw [hεeq, ← Real.rpow_add ht, ← Real.rpow_add ht]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

end Q484.Smooth
