import Q484.Quant.Scale
import Q484.Scales.Paper

namespace Q484.Quant
open Filter Topology Asymptotics Q484.Scales Real

theorem stageD_top {β L : ℝ} (hb : 0 < β) (hl : 0 < L) :
    Tendsto (stageD β L) atTop atTop := by
  have h : Tendsto (fun y : ℝ => log (stageD β L y)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop hb).const_mul_atTop (show 0 < (1 / L) / 2 by positivity))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (log_stageD_limit hb L).eventually (lt_mem_nhds
        (show (1 / L) / 2 < 1 / L from half_lt_self (by positivity)))] with y hy h
    exact ((lt_div_iff₀ (rpow_pos_of_pos hy β)).mp h).le
  refine (tendsto_exp_atTop.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact exp_log (rpow_pos_of_pos hy _)

theorem log_square_stageD {β L : ℝ} (hb : 0 < β) (hl : 0 < L) (c : ℝ) :
    Tendsto (fun y : ℝ => (c * log y)^2 / log (stageD β L y)) atTop (𝓝 0) := by
  have hh := (((isLittleO_log_rpow_atTop (half_pos hb)).tendsto_div_nhds_zero.const_mul c).pow 2).div
    (log_stageD_limit hb L) (by positivity)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change (c * (log y / y ^ (β/2)))^2 / (log (stageD β L y) / y ^ β) = _
  rw [← mul_div_assoc, div_pow, ← Real.rpow_mul_natCast hy.le, Nat.cast_ofNat,
    div_mul_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)]
  exact div_div_div_cancel_right₀ (rpow_pos_of_pos hy β).ne' _ _

theorem bounded_stage_paper {m : ℕ → ℕ} {y : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hy : Tendsto y atTop atTop) {β L e : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < L)
    (bounds : ∀ᶠ n in atTop, y n ≤ log (m n : ℝ) ∧ log (m n : ℝ) ≤ (y n)^e) :
    PaperScale m (fun n => ⌈stageD β L (y n)⌉₊) := by
  let d := fun n => stageD β L (y n)
  have hd : Tendsto d atTop atTop := (stageD_top hb hl).comp hy
  have ht : Tendsto (fun n => ⌈d n⌉₊) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hd.eventually (eventually_ge_atTop (b : ℝ))] with n h
    exact_mod_cast h.trans (Nat.le_ceil (d n))
  refine ⟨hm,ht,smooth_log hm ?_,?_⟩
  · refine isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [hy.eventually (eventually_ge_atTop 1),hd.eventually (eventually_gt_atTop 1),
      bounds, ((log_square_stageD hb hl e).comp hy).eventually (gt_mem_nhds hε)] with n yn dn hn hn'
    have h1 := log_le_log (zero_lt_one.trans_le (yn.trans hn.1)) hn.2
    rw [log_rpow (zero_lt_one.trans_le yn)] at h1
    have h2 := ((div_lt_iff₀ (log_pos dn)).mp hn').le
    have h3 := pow_le_pow_left₀ (log_nonneg (yn.trans hn.1)) h1 2
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (log (log (m n : ℝ))))]
    exact (h3.trans h2).trans (mul_le_mul_of_nonneg_left
      ((log_le_log (zero_lt_one.trans dn) (Nat.le_ceil (d n))).trans (le_abs_self _)) hε.le)
  · refine isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0),hd.eventually (eventually_ge_atTop 2),
      bounds, ((log_stageD_sublinear hb hb' L).comp hy).eventually (gt_mem_nhds (half_pos hε))]
      with n yn dn hn hn'
    have hd1 : 1 ≤ d n := by linarith
    have hh : (⌈d n⌉₊ : ℝ) ≤ (d n)^2 :=
      (Nat.ceil_lt_add_one (zero_le_one.trans hd1)).le.trans (by nlinarith)
    have hlog := log_le_log (zero_lt_one.trans_le (hd1.trans (Nat.le_ceil _))) hh
    rw [log_pow, Nat.cast_ofNat] at hlog
    have hsmall : log (d n) < ε / 2 * y n := (div_lt_iff₀ yn).mp hn'
    change ‖log (⌈d n⌉₊ : ℝ)‖ ≤ ε * ‖log (m n : ℝ)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (hd1.trans (Nat.le_ceil _))),
      abs_of_nonneg (yn.le.trans hn.1)]
    linarith [mul_le_mul_of_nonneg_left hn.1 hε.le]

end Q484.Quant

