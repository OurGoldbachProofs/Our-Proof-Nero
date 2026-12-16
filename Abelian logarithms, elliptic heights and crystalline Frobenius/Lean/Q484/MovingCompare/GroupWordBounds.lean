import Q484.MovingCompare.GroupExpense
namespace Q484.MovingCompare

theorem group_word_bounds (T c u dim len B : ℕ) (aMax extra Hbudget W : ℝ)
    (ha : 0 ≤ aMax) (hex : 0 ≤ extra)
    (he : 1 + c * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^extra)
    (hd : dim ≤ 2^u)
    (hw : (len:ℝ) * (u + (aMax+extra) + 1) ≤ W)
    (hj : (len:ℝ) * (B + Hbudget + ((T*T*c:ℕ):ℝ) + extra) ≤ W) :
    ((dim:ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^len ≤ (2:ℝ)^W ∧
    (len:ℝ) * ((B + Hbudget + Real.log ((T.factorial:ℝ)^c) / Real.log 2 + extra) *
      Real.log 2) ≤ W * Real.log 2 := by
  constructor
  · have hdim : (dim:ℝ) ≤ (2:ℝ)^(u:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hd
    have h₁ := mul_le_mul hdim (group_arch_cost T c aMax extra ha he) (by positivity) (by positivity)
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at h₁
    have h₂ : 1 ≤ (2:ℝ)^((u:ℝ)+(aMax+extra)) := Real.one_le_rpow (by norm_num) (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hw)
    rw [mul_comm (len:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    linarith only [h₁,h₂]
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (group_factorial_cost T c)) le_rfl) (Nat.cast_nonneg len)).trans hj

end Q484.MovingCompare
