import Q484.Tensor.Cost

namespace Q484.Tensor
open Real

/-- Uniform active size and repeat count. The logarithm of the padding
factor costs at most one natural log unit. -/
theorem uniform_gain (a r Y s U d : ℕ) (hu : 0 < U) (hd : 0 < d)
    (ha : 0 < a) (hr : 0 < r) (hy : 0 < Y)
    (hv : (a:ℝ)*r*Y ≤ 2^s*d*(1+1/(U:ℝ)^200))
    (haux : log d + log Y + 1 + 7*log 2 + 600*log U ≤ log r) :
    7*log 2 + 600*log U ≤ (s:ℝ)*log 2 - log a - 2*log Y := by
  have hU : (1:ℝ) ≤ U := by exact_mod_cast hu
  have he := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/(U:ℝ)^200)
  have ht : 1/(U:ℝ)^200 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hU)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hlog := Real.log_le_log (mul_pos (mul_pos ha' hr') hy') hv
  conv_rhs at hlog =>
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
  have hsub := cost_subtract (d := (d:ℝ)) (s := (s:ℝ)*log 2) (δ := 1)
    ha' hr' hy' (by linarith)
  linarith

end Q484.Tensor
