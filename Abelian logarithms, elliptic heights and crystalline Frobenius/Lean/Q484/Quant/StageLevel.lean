import Q484.Quant.Condition
import Q484.Quant.Stage

namespace Q484.Quant
open Filter Topology

def ScaleBound (b u : ℕ) (C : ℝ) : Prop :=
  C = (uniform_stage_scale b u).choose ∧
  ∀ j : ℕ, j ≤ u → ∀ Y y L : ℝ,
    0 ≤ y → y ≤ Y → 0 < L → Real.log L ≤ 3 * y →
    L ^ (2 * b) ≤ (((2 : ℝ) ^ (C * Y)) ^ (1 / (100 : ℝ) ^ j)) ^ ((1 : ℝ) / 20)

theorem stage_level (b u : ℕ) (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ScaleBound b u K ∧ ∀ j : ℕ, j ≤ u → ∀ Y y L m : ℝ,
      1 ≤ y → y ≤ Y → 0 < L → y ≤ Real.log L → Real.log L ≤ 3*y →
      ((2 : ℝ) ^ (K * Y)) ^ (1 / (100 : ℝ) ^ j) ≤ m →
      m ≤ 2 * (((2 : ℝ) ^ (K * Y)) ^ (1 / (100 : ℝ) ^ j)) →
      y ≤ Real.log m ∧ Real.log m ≤ (K + 1) * Real.log 2 * Y ∧
      L ^ (2 * b) ≤ m ^ ((1 : ℝ) / 20) := by
  let K := (uniform_stage_scale b u).choose
  obtain ⟨hK,h⟩ := (uniform_stage_scale b u).choose_spec
  change 0 < K at hK
  refine ⟨K,hK,⟨rfl,h⟩,?_⟩
  intro j hj Y y L m hy hy' hL hlo hhi hm hm'
  have hY := hy.trans hy'
  have hp := zero_lt_one.trans_le hy
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hpow := (h j hj Y y L hp.le hy' hL hhi).trans
    (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  refine ⟨?_,?_,hpow⟩
  · have hl := Real.log_le_log (pow_pos hL _) hpow
    rw [Real.log_pow, Real.log_rpow hmp] at hl
    have hnat : (1 : ℝ) ≤ ((2*b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*b by omega)
    linarith [le_mul_of_one_le_left (hp.le.trans hlo) hnat]
  · have hl := Real.log_le_log hmp hm'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hl
    have hu : 1 / (100:ℝ)^j ≤ 1 := one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
    have hY' := zero_lt_one.trans_le hY
    linarith [mul_le_of_le_one_left (show 0 ≤ K * Y * Real.log 2 by positivity) hu,
      le_mul_of_one_le_right h2.le hY]

theorem stageD_le_level {β L : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < L) :
    ∀ᶠ y : ℝ in atTop, ∀ m : ℝ, 0 < m → y ≤ Real.log m → 1 ≤ stageD β L y ∧
      stageD β L y ≤ m := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (log_stageD_sublinear hb hb' L).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with y hy h
  intro m hm hlog
  have hy' := zero_lt_one.trans hy
  refine ⟨Real.one_le_rpow hy.le (div_nonneg (Nat.cast_nonneg _) hl.le),?_⟩
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hy' _) hm).mp
  exact (by
    change Real.log (stageD β L y) / y < 1 at h
    exact ((div_lt_iff₀ hy').mp h).le.trans (by simpa only [one_mul] using hlog))

end Q484.Quant



