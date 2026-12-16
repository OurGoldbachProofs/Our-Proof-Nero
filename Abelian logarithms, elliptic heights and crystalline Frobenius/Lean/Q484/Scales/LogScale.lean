import Q484.Scales.PaperDefs

namespace Q484.Scales

open Filter Asymptotics

private theorem log_smoothR_eq {m : ℕ} (hm : 1 < m) :
    Real.log (smoothR m) =
      (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 2)) ^ 2 / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  unfold smoothR X Real.logb
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_div hp.ne' h₂.ne']
  field_simp

theorem smooth_log {m D : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : (fun i => Real.log (Real.log (m i : ℝ)) ^ 2) =o[atTop]
      (fun i => Real.log (D i : ℝ))) :
    (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i : ℝ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun i => Real.log (Real.log (m i : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hm))
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop |Real.log (Real.log 2)|),
    h.def (show 0 < ε * Real.log 2 / 4 by positivity)] with i hi hb he
  simp only [Real.norm_eq_abs] at he
  rw [abs_of_nonneg (sq_nonneg (Real.log (Real.log (m i : ℝ))))] at he
  rw [Real.norm_eq_abs, log_smoothR_eq hi, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, div_le_iff₀ h₂]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (Real.log (Real.log (m i : ℝ)) + Real.log (Real.log 2))]

theorem smooth_top : Tendsto smoothR atTop atTop := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Real.log (Real.log 2) ≤ 0 := by
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [Real.log_le_sub_one_of_pos h₂]
  have ht : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun m => Real.log (smoothR m)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop (Real.log 2)),
      ht.eventually (eventually_ge_atTop b)] with m hm hu hb
    rw [log_smoothR_eq hm, le_div_iff₀ h₂]
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) h₂.le (by linarith)
  have he := Real.tendsto_exp_atTop.comp hl
  have heq : (Real.exp ∘ (fun m => Real.log (smoothR m))) = smoothR := by
    funext m
    exact Real.exp_log (by unfold smoothR; positivity)
  rwa [heq] at he

end Q484.Scales
