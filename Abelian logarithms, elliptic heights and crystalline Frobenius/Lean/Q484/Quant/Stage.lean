import Q484.Criterion.Quantitative
import Q484.Quant.Scale
import Q484.Quant.Fraction

namespace Q484.Quant

open Filter Topology

theorem stage_fraction {β L a c : ℝ} (hb : 0 < β) (hl : 0 < L)
    (hc : 0 < c) (hg : L * β < a) (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, 0 < groupCount β y ∧
      C * stageD β L y ^ (-a) <
        (c / ((groupCount β y : ℝ) * Real.log y)) ^ groupCount β y ∧
      stageD β L y ^ L = y ^ groupCount β y := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (groupCount_limit hb).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    fraction_eventually_gt c β L a C hc hl hg] with y hy ht hf
  have hy' := zero_lt_one.trans hy
  have hpos : 0 < groupCount β y := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    simp [he] at ht
  refine ⟨hpos, hf _ hpos ?_, ?_⟩
  · apply (le_div_iff₀ (Real.log_pos hy)).mp
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg hy'.le β) (Real.log_pos hy).le)
  · rw [stageD, ← Real.rpow_mul hy'.le, div_mul_cancel₀ _ hl.ne', Real.rpow_natCast]

theorem stage_parameters {a c ε w s : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (he : 0 < ε) (hw : 1 ≤ w) (hs : w ≤ s) :
    ∃ β L : ℝ, 0 < β ∧ β < 1 ∧ a * c * w < L ∧ L * β < a ∧
      Tendsto (fun y : ℝ => Real.log (stageD β L y) / y) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x / Real.log (stageD β L (x ^ ((c + ε) * s))))
        atTop (𝓝 0) ∧
      ∀ d : ℝ, 0 < d → ∀ C : ℝ, ∀ᶠ y : ℝ in atTop,
        C * stageD β L y ^ (-a) <
          (d / ((groupCount β y : ℝ) * Real.log y)) ^ groupCount β y := by
  have hc' := zero_lt_one.trans_le hc
  have hw' := zero_lt_one.trans_le hw
  obtain ⟨β,L,hb,hlo,hhi,hL,_,hg⟩ :=
    Criterion.quantitative_stage a c ε w s ha hc' he hw' hs
  have hl := (mul_pos (mul_pos ha hc') hw').trans hL
  have hb' : β < 1 := hhi.trans_le
    ((div_le_iff₀ (mul_pos hc' hw')).mpr (by rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hc hw))
  refine ⟨β,L,hb,hb',hL,hg,log_stageD_sublinear hb hb' L,
    previous_stage_limit hb hl (mul_pos (add_pos hc' he) (hw'.trans_le hs)) hlo, ?_⟩
  intro d hd C
  exact (stage_fraction hb hl hd hg C).mono fun _ h => h.2.1

end Q484.Quant
