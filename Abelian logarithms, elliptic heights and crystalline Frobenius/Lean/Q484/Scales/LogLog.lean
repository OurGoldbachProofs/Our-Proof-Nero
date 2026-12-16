import Mathlib

open Filter Topology Asymptotics

namespace Q484.Scales

theorem logLog_sq_isLittleO (C K : ℕ) (hK : 0 < K) :
    (fun r : ℕ => Real.log (Real.log ((((2 : ℕ) ^ (r ^ C)) ^ K : ℕ) : ℝ)) ^ 2)
      =o[atTop] (fun r : ℕ => (r : ℝ)) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog := (isLittleO_log_rpow_atTop hhalf).tendsto_div_nhds_zero
  have hconst := (tendsto_const_nhds
    (x := Real.log ((K : ℝ) * Real.log 2))).div_atTop (tendsto_rpow_atTop hhalf)
  have h : Tendsto (fun x : ℝ =>
      ((Real.log ((K : ℝ) * Real.log 2) + C * Real.log x) / x ^ (1 / 2 : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Pi.add_apply, Pi.div_apply, Pi.mul_apply, add_div, mul_div_assoc,
      mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
      (hconst.add (hlog.const_mul (C : ℝ))).pow 2
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)] with r hr hbound
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((r : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Function.comp_apply, div_pow, hpow] at hbound
  simp only [Real.norm_eq_abs, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  rw [show (K : ℝ) * ((r : ℝ) ^ C * Real.log 2) =
      (K : ℝ) * Real.log 2 * (r : ℝ) ^ C by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hr : (0 : ℝ) < r)).mp hbound).le

end Q484.Scales
