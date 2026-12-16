import Q484.Tensor.CoordinateGain

namespace Q484.MovingCompare
open Real
set_option maxHeartbeats 1200000

theorem tile_budget {Q d f U w b : ℕ} {D η : ℝ}
    (hd : 0 < d) (hf : 0 < f) (hu : 0 < U)
    (hbudget : (Q:ℝ)/d ≤ (2:ℝ)^w * exp (-(η/2 * log D)))
    (hsize : (w:ℝ)*log 2 + log f + log 2 + b*log U ≤ η/2 * log D) :
    Q*f*2*U^b ≤ d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hu' : (0:ℝ) < U := by exact_mod_cast hu
  have hc : (2:ℝ)^w * exp (-(η/2 * log D)) * (f*2*(U:ℝ)^b) ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith
  have hm := (mul_le_mul_of_nonneg_right hbudget
    (by positivity : 0 ≤ (f:ℝ)*2*(U:ℝ)^b)).trans hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hd',one_mul,← mul_assoc,← mul_assoc] at hm
  exact_mod_cast hm

end Q484.MovingCompare
