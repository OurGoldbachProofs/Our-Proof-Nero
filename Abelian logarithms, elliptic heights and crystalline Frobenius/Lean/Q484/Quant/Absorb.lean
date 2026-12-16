import Mathlib

namespace Q484.Quant

/-- Uniform change of height and additive cost when rescaling the marked point. -/
theorem absorb_height {C D L E : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hL : 0 < L) (hE : 0 < E) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ H H' : ℝ, 2 ≤ H → 2 ≤ H' → H' ≤ H ^ D →
      L + (2 : ℝ) ^ (C * (Real.log H') ^ E) ≤
        (2 : ℝ) ^ (C' * (Real.log H) ^ E) := by
  have ht : (0 : ℝ) < 2 := by norm_num
  have ht' : (1 : ℝ) < 2 := by norm_num
  have hlog := Real.log_pos ht'
  have hlogL := Real.log_pos (show 1 < L + 1 by linarith)
  refine ⟨Real.log (L + 1) / Real.log 2 / (Real.log 2) ^ E + C * D ^ E,
    by positivity, ?_⟩
  intro H H' hH hH' hbound
  have hu := Real.log_pos (ht'.trans_le hH)
  have hv := Real.log_pos (ht'.trans_le hH')
  have hscale : (Real.log H') ^ E ≤ D ^ E * (Real.log H) ^ E := by
    have h := Real.log_le_log (ht.trans_le hH') hbound
    rw [Real.log_rpow (ht.trans_le hH)] at h
    rw [← Real.mul_rpow hD.le hu.le]
    exact Real.rpow_le_rpow hv.le h hE.le
  have hcost : L + 1 ≤ (2 : ℝ) ^
      (Real.log (L + 1) / Real.log 2 / (Real.log 2) ^ E * (Real.log H) ^ E) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos ht _)).mp
    rw [Real.log_rpow ht]
    apply (div_le_iff₀ hlog).mp
    calc
      _ = Real.log (L + 1) / Real.log 2 / (Real.log 2) ^ E * (Real.log 2) ^ E :=
        (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlog E).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlog.le (Real.log_le_log ht hH) hE.le) (by positivity)
  have hbase : 1 ≤ (2 : ℝ) ^ (C * (Real.log H') ^ E) :=
    Real.one_le_rpow ht'.le (by positivity)
  rw [add_mul, Real.rpow_add ht]
  calc
    _ ≤ (L + 1) * (2 : ℝ) ^ (C * (Real.log H') ^ E) := by
      rw [add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right hL.le hbase) le_rfl
    _ ≤ _ := by
      apply mul_le_mul hcost _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le ht'.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hscale hC.le

end Q484.Quant
