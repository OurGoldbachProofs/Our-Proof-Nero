import Q484.Scales.PaperDefs

open Filter Asymptotics
open scoped Topology

namespace Q484.Scales

theorem precision_limit {m D : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hd : Tendsto D atTop atTop)
    (hl : (fun i => Real.log (D i : ℝ)) =o[atTop] (fun i => Real.log (m i : ℝ)))
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i : ℝ)))
    (a c : ℝ) :
    Tendsto (fun i => Real.log (precision a (m i) (D i) * smoothR (m i)^c) /
      Real.log (m i : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => 1 + 2*a * (Real.log (D i : ℝ) / Real.log (m i : ℝ)) +
      c * (Real.log (smoothR (m i)) / Real.log (m i : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hl.tendsto_div_nhds_zero.const_mul (2*a))).add
          ((hr.trans hl).tendsto_div_nhds_zero.const_mul c)
  apply h.congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 1),
    hd.eventually (eventually_gt_atTop 0)] with i hmi hdi
  have h₁ : (1 : ℝ) < m i := by exact_mod_cast hmi
  have h₂ : (0 : ℝ) < D i := by exact_mod_cast hdi
  have h₃ : (0 : ℝ) < m i := zero_lt_one.trans h₁
  have h₄ := smoothR_pos (m i)
  dsimp only [precision]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul h₃.ne' (by positivity), Real.log_rpow h₂, Real.log_rpow h₄,
    add_div, add_div, div_self (Real.log_pos h₁).ne']
  ring

end Q484.Scales
