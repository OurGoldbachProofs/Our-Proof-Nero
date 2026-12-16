import Q484.Readout.WordExpansion

namespace Q484.Readout

open scoped NNReal ENNReal

private theorem wordMajorant {d : ℕ}
    (p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < p.radius) (z : Fin d → ℂ) (hz : (d : ℝ) * ‖z‖ ≤ r) :
    Summable (fun w : Σ n : ℕ, Fin n → Fin d => ‖p w.1‖ * ‖z‖ ^ w.1) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) ?_
    (p.summable_norm_mul_pow hr)
  intro n
  rw [tsum_fintype]
  change (∑ _ : Fin n → Fin d, ‖p n‖ * ‖z‖ ^ n) ≤ ‖p n‖ * (r : ℝ) ^ n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  calc
    _ = ‖p n‖ * ((d : ℝ) * ‖z‖) ^ n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz n) (norm_nonneg _)

/-- Absolute convergence of the expansion indexed by ordered coordinate words. -/
theorem hasFPowerSeriesAt_wordExpansion {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} (hf : HasFPowerSeriesAt f p 0) :
    ∃ (r : ℝ), 0 < r ∧ ∀ z : Fin d → ℂ, ‖z‖ < r →
      HasSum (fun w : Σ n : ℕ, Fin n → Fin d =>
        p w.1 (fun j => Pi.single (w.2 j) 1) * ∏ i, z (w.2 i)) (f z) := by
  obtain ⟨R, h⟩ := hf
  obtain ⟨r, hpos, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hpos)
  refine ⟨
    (r : ℝ) / ((d : ℝ) + 1), by positivity, ?_⟩
  intro z hz
  have hmul := (lt_div_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mp hz
  have hz' : ‖z‖ < (r : ℝ) := by nlinarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) d]
  have hball : z ∈ Metric.eball (0 : Fin d → ℂ) R := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero]
    apply lt_trans _ hr
    rw [eNorm_lt_coe]
    exact_mod_cast hz'
  have hsum := h.hasSum hball
  rw [zero_add] at hsum
  refine HasSum.sigma_of_hasSum hsum (fun n => ?_) ?_
  · rw [wordExpansion (p n) z]
    exact hasSum_fintype _
  · have hbound : (d : ℝ) * ‖z‖ ≤ r := by nlinarith [norm_nonneg z]
    exact Summable.of_norm_bounded (wordMajorant p (hr.trans_le h.r_le) z hbound)
      (fun w => wordTerm_norm_le (p w.1) z w.2)

theorem analyticWordExpansion {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) (r : ℝ), 0 < r ∧
      ∀ z : Fin d → ℂ, ‖z‖ < r →
        HasSum (fun w : Σ n : ℕ, Fin n → Fin d => a w * ∏ i, z (w.2 i)) (f z) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨fun w => p w.1 (fun j => Pi.single (w.2 j) 1), hasFPowerSeriesAt_wordExpansion hp⟩

end Q484.Readout


