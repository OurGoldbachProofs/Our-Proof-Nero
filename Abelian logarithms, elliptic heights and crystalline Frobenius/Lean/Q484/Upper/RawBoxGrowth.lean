import Q484.Scales.CoordinateSample

namespace Q484.Upper

theorem rawBoxGrowth {J m n e : ℕ} {H t : ℝ}
    (ht : 2 ≤ t) (hJ : (J:ℝ) ≤ m*t^e) (hH : H ≤ t) (hn : (n:ℝ) ≤ t) :
    Real.exp (J * H) ^ n ≤ (2:ℝ)^((m:ℝ)*t^(e+3)) := by
  have ht₀ : 0 ≤ t := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hlog : 1/2 ≤ Real.log 2 := by norm_num at hl; linarith
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
  calc
    _ ≤ t * ((m*t^e)*t) := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))
        (Nat.cast_nonneg n)).trans (mul_le_mul hn (mul_le_mul_of_nonneg_right hJ ht₀)
          (by positivity) ht₀)
    _ ≤ Real.log 2 * ((m:ℝ)*t^(e+3)) := by
      rw [pow_add]
      have h₁ : 1 ≤ Real.log 2 * t := by
        exact le_trans (by norm_num : (1:ℝ) ≤ 1/2*2) (mul_le_mul hlog ht (by norm_num) (by linarith))
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)*t^e*t^2 by positivity)]

end Q484.Upper
