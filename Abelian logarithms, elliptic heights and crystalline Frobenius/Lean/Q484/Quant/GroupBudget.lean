import Q484.Quant.Stage

namespace Q484.Quant
open Filter Topology Real

theorem group_rounding (N r : ℕ) (hr : 0 < r) (hN : 16 * (r : ℝ) ≤ N) :
    ∃ k : ℕ, 8 * (r * k) ≤ N ∧ (N : ℝ) ≤ 16 * r * k := by
  have hd : 0 < 8 * (r : ℝ) := by positivity
  refine ⟨⌊(N : ℝ) / (8 * r)⌋₊, ?_, ?_⟩
  · have h := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hd.le))
    rw [mul_comm, mul_assoc] at h
    exact_mod_cast h
  · have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((N : ℝ) / (8 * r)))
    linarith

theorem group_budget {β L a c : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hl : 0 < L) (hc : 0 < c) (hg : L * β < a) (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ N : ℕ, c * y / log y ≤ N →
      ∃ (k : ℕ) (x : ℝ), 8 * (groupCount β y * k) ≤ N ∧
        0 ≤ x ∧ x ≤ 1 ∧ x ≤ k * (1 / (2 * y)) ∧
        C * stageD β L y ^ (-(2 * a) / 2) ≤ (x / 2) ^ groupCount β y := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop c), (smaller_power_limit hb').eventually
    (gt_mem_nhds (show 0 < c / 16 by positivity)),
    stage_fraction hb hl (show 0 < c / 64 by positivity) hg C] with y hy hyc hs hf
  intro N hN
  have hy0 := zero_lt_one.trans hy
  have hlog := log_pos hy
  have hr := hf.1
  have hr1 : (1 : ℝ) ≤ groupCount β y := by exact_mod_cast Nat.succ_le_of_lt hr
  have hp : 0 < (groupCount β y : ℝ) * log y := by positivity
  have hmul := (div_le_iff₀ hlog).mp hN
  have hsize : 16 * (groupCount β y : ℝ) ≤ N := by
    have hfloor : (groupCount β y : ℝ) * log y ≤ y ^ β :=
      (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (rpow_nonneg hy0.le _) hlog.le))
    change y ^ β / y ^ (1 : ℝ) < c / 16 at hs
    rw [rpow_one, div_lt_iff₀ hy0] at hs
    apply (mul_le_mul_iff_left₀ hlog).mp
    linarith
  obtain ⟨k, hk, hk'⟩ := group_rounding N _ hr hsize
  refine ⟨k, c / (32 * ((groupCount β y : ℝ) * log y)), hk, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 32 * ((groupCount β y : ℝ) * log y))]
    have h := le_mul_of_one_le_left hlog.le hr1
    linarith
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hk' hlog.le]
  · rw [show -(2 * a) / 2 = -a by ring,
      show c / (32 * ((groupCount β y : ℝ) * log y)) / 2 =
        c / 64 / ((groupCount β y : ℝ) * log y) by ring]
    exact hf.2.1.le

end Q484.Quant
