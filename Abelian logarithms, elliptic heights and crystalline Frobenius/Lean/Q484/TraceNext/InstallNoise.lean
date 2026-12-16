import Q484.TraceNext.InstallGain

namespace Q484.TraceNext

theorem installNoise {m R Q z E x y z' : ℝ}
    (hm : 1 ≤ m) (hR : 2 ≤ R) (hQ : m ≤ Q) (hz : 0 ≤ z)
    (hE : 2*(2*(z+1)+1) ≤ E) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz' : 0 ≤ z') :
    (2 : ℝ)^(m*(2*R)^(2*z+2)) * (x+y) ≤
      ((2 : ℝ)^(Q*R^E) * (x+y) + z') / 2 := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hpow : 1 ≤ R^(2*(2*z+2)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hgap : 1 + m*(2*R)^(2*z+2) ≤ Q*R^E := by
    calc
      _ ≤ 1 + m*R^(2*(2*z+2)) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (installDouble hR (by linarith : 0 ≤ 2*z+2)) hm0)
      _ ≤ m*R^(2*(2*z+2)+1) := by
        rw [Real.rpow_add hR0, Real.rpow_one, ← mul_assoc]
        have h := one_le_mul_of_one_le_of_one_le hm hpow
        linarith only [h, mul_le_mul_of_nonneg_left hR (zero_le_one.trans h)]
      _ ≤ _ := mul_le_mul hQ (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
        (by positivity) (hm0.trans hQ)
  have hcoef := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hgap
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hcoef
  linarith only [mul_le_mul_of_nonneg_right hcoef (add_nonneg hx hy), hz']

end Q484.TraceNext
