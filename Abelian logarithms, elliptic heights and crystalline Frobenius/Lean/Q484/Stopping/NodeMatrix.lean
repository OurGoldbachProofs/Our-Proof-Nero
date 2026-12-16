import Q484.Scales.CriterionBudget
import Q484.Scales.Paper

namespace Q484.Stopping
open Q484.Scales Filter

theorem node_matrix {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ s : ℕ, s ≤ auxU k (m i) →
      (Real.exp (((k:ℝ)+6)*m i*Real.log (m i)))^s ≤
        (2:ℝ)^((m i:ℝ)*smoothR (m i)^1) := by
  filter_upwards [h.m_top.eventually (grid_size hk (k+6)),
    h.m_top.eventually (eventually_gt_atTop 0),
    (h.U_R k ((2:ℕ):ℝ) zero_lt_one).def zero_lt_one] with i hg hm hr
  change 0 < m i at hm
  have hpow : (m i:ℝ)^(k+6) ≤ (2:ℝ)^(auxU k (m i)) := by exact_mod_cast hg
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hl
  rw [Real.rpow_one, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _), one_mul] at hr
  intro s hs
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs' : (s:ℝ) ≤ auxU k (m i) := by exact_mod_cast hs
  have hu : (s:ℝ) * auxU k (m i) ≤ smoothR (m i) := (mul_le_mul_of_nonneg_right hs'
    (Nat.cast_nonneg (α := ℝ) (auxU k (m i)))).trans (by rw [← sq]; exact hr)
  rw [pow_one, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  calc
    _ = (m i:ℝ) * s * (((k:ℝ)+6) * Real.log (m i)) := by ring
    _ ≤ (m i:ℝ) * s * ((auxU k (m i):ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = Real.log 2 * ((m i:ℝ) * ((s:ℝ) * auxU k (m i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
      (by positivity)) h₂.le

end Q484.Stopping

