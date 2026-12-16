import Q484.Spectral.SweepRates

namespace Q484.Spectral
open Filter Real

noncomputable def sweepCommonRate (d r C : ℝ) (R : ℕ) : ℝ :=
  min (d * R) ((-log r / log 2) * R - C / 2)

theorem sweepCommonRate_tendsto {d r : ℝ} (C : ℝ)
    (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (sweepCommonRate d r C) atTop atTop := by
  have hlog : 0 < -log r / log 2 :=
    div_pos (neg_pos.mpr (log_neg hr hr1)) (log_pos (by norm_num))
  have ht : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun y => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (y / d)),
    ht.eventually (eventually_ge_atTop ((y + C / 2) / (-log r / log 2)))]
    with R h₁ h₂
  exact le_min ((div_le_iff₀' hd).mp h₁) (le_sub_iff_add_le.mpr ((div_le_iff₀' hlog).mp h₂))

theorem sweepCommonRate_bounds (d r C A : ℝ) (R N : ℕ)
    (hr : 0 < r) (hA : A ≤ C * N) :
    (2 : ℝ) ^ (A / 2) * r ^ (R * N) ≤
      (2 : ℝ) ^ (-(sweepCommonRate d r C R) * N) ∧
    ⌈sweepCommonRate d r C R * N⌉₊ ≤ ⌈d * ((R : ℝ) * N)⌉₊ := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  constructor
  · have htwo : (0 : ℝ) < 2 := by norm_num
    have hbase : (2 : ℝ) ^ (log r / log 2) = r := by
      rw [rpow_def_of_pos htwo, mul_div_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne',
        exp_log hr]
    have hpow : r ^ (R * N) = (2 : ℝ) ^ ((log r / log 2) * ((R * N : ℕ) : ℝ)) := by
      rw [rpow_mul htwo.le, rpow_natCast, hbase]
    rw [hpow, ← rpow_add htwo, Nat.cast_mul]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have hb : sweepCommonRate d r C R ≤ (-log r / log 2) * R - C / 2 :=
      min_le_right _ _
    rw [neg_div] at hb
    linarith only [hA, mul_le_mul_of_nonneg_right hb hn]
  · apply Nat.ceil_mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn

theorem sweep_common_rate (b q : ℕ) (u r C : ℝ) (hq : 0 < q)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hr : 0 < r) (hr1 : r < 1) :
    let d := u * q - (1 - u) * b
    Tendsto (sweepCommonRate d r C) atTop atTop ∧
    ∀ (R N : ℕ) (A : ℝ), A ≤ C * N →
      (2 : ℝ) ^ (A / 2) * r ^ (R * N) ≤
        (2 : ℝ) ^ (-(sweepCommonRate d r C R) * N) ∧
      ⌈sweepCommonRate d r C R * N⌉₊ ≤ ⌈d * ((R : ℝ) * N)⌉₊ := by
  intro d
  have hd : 0 < d := by
    unfold d
    linarith [(div_lt_iff₀ (by positivity : 0 < (b : ℝ) + q)).mp hu]
  exact ⟨sweepCommonRate_tendsto C hd hr hr1,
    fun R N A => sweepCommonRate_bounds d r C A R N hr⟩

end Q484.Spectral
