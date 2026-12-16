import Q484.Spectral.SweepThreshold

namespace Q484.Spectral

theorem patternEntropy_le_log_three (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    patternEntropy x ≤ Real.log 3 / Real.log 2 := by
  refine (sweepEntropyBound x (2/3) x hx (by norm_num) le_rfl le_rfl).trans_eq ?_
  unfold patternEntropy sweepSlope
  rw [show (1:ℝ) - 2/3 = 1/3 by norm_num,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    Real.log_one, Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  <;> ring

end Q484.Spectral
