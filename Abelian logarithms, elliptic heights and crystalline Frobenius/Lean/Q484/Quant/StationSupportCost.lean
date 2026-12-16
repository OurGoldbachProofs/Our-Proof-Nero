import Q484.Quant.DiscCardActual
import Q484.Scales.CriterionBudget

namespace Q484.Quant
open Filter Real Q484.Scales

private theorem log_grid_plus_one {n U : ℕ} (h : n ≤ 2^U) :
    Real.log ((n : ℝ) + 1) ≤ (U : ℝ) + 1 := by
  have h' : (n : ℝ) ≤ (2 : ℝ)^U := by exact_mod_cast h
  have hn : (n : ℝ) + 1 ≤ (2 : ℝ)^(U+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := U)]
  refine (Real.log_le_log (by positivity) hn).trans ?_
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))

theorem station_support_cost {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d v : ℕ) :
    ∀ᶠ i in atTop, ∀ n g : ℕ, n ≤ 2^(auxU k (m i)) → g ≤ m i^d →
      Real.log (((n : ℝ) + 1) * ((g : ℝ) + 1)^v) ≤ m i := by
  filter_upwards [h.m_top.eventually (grid_size hk d), aux_degree_eventually h k,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (2 * (v+1)))] with i hd hm hu
  intro n g hn hg
  change 2 * (v + 1) ≤ auxU k (m i) at hu
  let U := auxU k (m i)
  have hU : (2 : ℝ) * (v+1) ≤ U := by exact_mod_cast hu
  have h1 : 1 ≤ (U:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have h2 : (U:ℝ)^2 ≤ (m i:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < auxU k (m i))
      (by decide : 2 ≤ 110)).trans hm
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  refine (add_le_add (log_grid_plus_one hn)
    (mul_le_mul_of_nonneg_left (log_grid_plus_one (hg.trans hd)) (Nat.cast_nonneg v))).trans ?_
  change (U:ℝ) + 1 + v * ((U:ℝ) + 1) ≤ m i
  linarith only [mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg U), h2,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ (v:ℝ)+1 by positivity)]

end Q484.Quant
