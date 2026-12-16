import Mathlib

namespace Q484.Scales

theorem spacing_exp {m N L q : ℕ} {z : ℂ} (hz : z ≠ 0) (hN : 1 ≤ N)
    (hL : 1 ≤ L) (hq : 1 ≤ q) (hLm : L ≤ m) (hqm : q ≤ m)
    (hlarge : 2 / ‖z‖ ≤ (m : ℝ)) :
    2 * Real.exp (-(3 * Real.log (m : ℝ))) ≤ ‖(N : ℂ) * z / L / q‖ := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hz' := norm_pos_iff.mpr hz
  have hzm : 2 / (m : ℝ) ≤ ‖z‖ := by
    rw [div_le_iff₀ hm, mul_comm]
    exact (div_le_iff₀ hz').mp hlarge
  have hexp : Real.exp (3 * Real.log (m : ℝ)) = (m : ℝ) ^ 3 := by
    have h : Real.log ((m : ℝ) ^ 3) = 3 * Real.log (m : ℝ) := by
      rw [Real.log_pow]
      norm_num
    rw [← h, Real.exp_log (by positivity)]
  simp only [Real.exp_neg, hexp, norm_div, norm_mul, Complex.norm_natCast]
  calc
    _ = 2 / (m : ℝ) / m / m := by field_simp
    _ ≤ (N : ℝ) * ‖z‖ / L / q := by
      refine (div_le_div_of_nonneg_left (by positivity) hq' (Nat.cast_le.mpr hqm)).trans ?_
      apply div_le_div_of_nonneg_right _ hq'.le
      refine (div_le_div_of_nonneg_left (by positivity) hl (Nat.cast_le.mpr hLm)).trans ?_
      apply div_le_div_of_nonneg_right _ hl.le
      exact hzm.trans (le_mul_of_one_le_left hz'.le hn)

end Q484.Scales
