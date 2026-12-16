import Q484.Spectral.SweepCommonRate

namespace Q484.Spectral
open Filter Real

theorem sweep_threshold_factor {ε l : ℝ} (he : 0 ≤ ε)
    (hl : log (1 + 3 * ε) / log 2 < l) :
    0 < (2 : ℝ) ^ (-l) * (1 + 3 * ε) ∧ (2 : ℝ) ^ (-l) * (1 + 3 * ε) < 1 := by
  have hp : 0 < 1 + 3 * ε := by positivity
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hlog := (div_lt_iff₀' (log_pos (by norm_num : (1 : ℝ) < 2))).mp hl
  have hpow : 1 + 3 * ε < (2 : ℝ) ^ l := by
    rw [rpow_def_of_pos htwo]
    exact (log_lt_iff_lt_exp hp).mp hlog
  refine ⟨by positivity, ?_⟩
  rw [rpow_neg htwo.le, inv_mul_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ l), mul_one]
  exact hpow

/-- Appendix B, lines 5183–5193. The two strict thresholds supply one
diverging scale and a negligible logarithmic denominator cost. -/
theorem sweep_threshold_rates (s b q : ℕ) (ε l u C : ℝ) (hq : 0 < q)
    (he : 0 ≤ ε) (hl : log (1 + 3 * ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    let r := (2 : ℝ) ^ (-l) * (1 + 3 * ε)
    let d := u * q - (1 - u) * b
    0 < r ∧ r < 1 ∧
    Tendsto (sweepCommonRate d r C) atTop atTop ∧
    (∀ (R N : ℕ) (A : ℝ), A ≤ C * N →
      (2 : ℝ) ^ (A / 2) * r ^ (R * N) ≤
        (2 : ℝ) ^ (-(sweepCommonRate d r C R) * N) ∧
      ⌈sweepCommonRate d r C R * N⌉₊ ≤ ⌈d * ((R : ℝ) * N)⌉₊) ∧
    Tendsto (fun R : ℕ =>
      log (2 + (b : ℝ) * R ^ (s+3)) / (R : ℝ) ^ (s+2)) atTop (nhds 0) ∧
    Tendsto (fun R : ℕ =>
      (log (2 + (b : ℝ) * R ^ (s+3)) / log 2) / (R : ℝ) ^ (s+2))
      atTop (nhds 0) := by
  intro r d
  obtain ⟨hr, hr1⟩ := sweep_threshold_factor he hl
  obtain ⟨ht, hb⟩ := sweep_common_rate b q u r C hq hu hr hr1
  exact ⟨hr, hr1, ht, hb, sweep_denominator_negligible s b, sweep_denominator_log₂ s b⟩

end Q484.Spectral
