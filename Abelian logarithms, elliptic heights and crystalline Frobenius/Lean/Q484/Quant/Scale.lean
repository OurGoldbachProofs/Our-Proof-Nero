import Mathlib

open Filter Topology Asymptotics

namespace Q484.Quant

noncomputable def groupCount (β y : ℝ) : ℕ := ⌊y ^ β / Real.log y⌋₊

noncomputable def stageD (β L y : ℝ) : ℝ :=
  y ^ ((groupCount β y : ℝ) / L)

theorem log_stageD {β L y : ℝ} (hy : 0 < y) :
    Real.log (stageD β L y) = (groupCount β y : ℝ) * Real.log y / L := by
  rw [stageD, Real.log_rpow hy]
  ring

theorem groupCount_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun y : ℝ => (groupCount β y : ℝ) * Real.log y / y ^ β)
      atTop (𝓝 1) := by
  have h := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
  have hl : Tendsto (fun y : ℝ => 1 - Real.log y / y ^ β) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hy) β
    have ht := (div_lt_iff₀ (Real.log_pos hy)).mp
      (Nat.lt_floor_add_one (y ^ β / Real.log y))
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    unfold groupCount
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hy) β
    rw [div_le_iff₀ hp, one_mul]
    exact (le_div_iff₀ (Real.log_pos hy)).mp
      (Nat.floor_le (div_nonneg hp.le (Real.log_pos hy).le))

theorem log_stageD_limit {β : ℝ} (hβ : 0 < β) (L : ℝ) :
    Tendsto (fun y : ℝ => Real.log (stageD β L y) / y ^ β)
      atTop (𝓝 (1 / L)) := by
  refine ((groupCount_limit hβ).div_const L).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change (groupCount β y : ℝ) * Real.log y / y ^ β / L =
    Real.log (stageD β L y) / y ^ β
  rw [log_stageD hy]
  ring

theorem smaller_power_limit {a b : ℝ} (hab : a < b) :
    Tendsto (fun y : ℝ => y ^ a / y ^ b) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y ^ (-(b - a)) = y ^ a / y ^ b
  rw [neg_sub, Real.rpow_sub hy]

theorem log_stageD_sublinear {β : ℝ} (hβ : 0 < β) (hb : β < 1) (L : ℝ) :
    Tendsto (fun y : ℝ => Real.log (stageD β L y) / y) atTop (𝓝 0) := by
  have h := (log_stageD_limit hβ L).mul (smaller_power_limit hb)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change Real.log (stageD β L y) / y ^ β * (y ^ β / y ^ (1 : ℝ)) =
    Real.log (stageD β L y) / y
  rw [Real.rpow_one, div_mul_div_cancel₀ (Real.rpow_pos_of_pos hy β).ne']

theorem previous_stage_limit {β L e : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (he : 0 < e) (hgap : 1 / e < β) :
    Tendsto (fun x : ℝ => x / Real.log (stageD β L (x ^ e))) atTop (𝓝 0) := by
  have h := (smaller_power_limit ((div_lt_iff₀ he).mp hgap)).div
    ((log_stageD_limit hβ L).comp (tendsto_rpow_atTop he)) (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Pi.div_apply, Function.comp_apply, Real.rpow_one, mul_comm β e, Real.rpow_mul hx.le]
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx e) β).ne' _ _

theorem log_y_over_log_stageD {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Tendsto (fun y : ℝ => Real.log y / Real.log (stageD β L y)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.div
    (log_stageD_limit hβ L) (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hy β).ne' _ _

end Q484.Quant
