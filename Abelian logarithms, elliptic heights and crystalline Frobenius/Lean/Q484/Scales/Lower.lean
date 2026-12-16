import Q484.Scales.Base
import Q484.Scales.Time

namespace Q484.Scales

open Filter Asymptotics

theorem count_isLittleO_log_degree {b : ℕ} (hb : 0 < b) (j : ℕ) :
    (fun r : ℕ => (count b r j : ℝ)) =o[atTop]
      (fun r => Real.log (degree b r j : ℝ)) := by
  have hl : Tendsto (fun r => Real.log (window b r j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (window_top hb j))
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [tendsto_atTop.1 hl (1 / ε)] with r hr
  have hy : 1 ≤ ε * Real.log (window b r j : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hr
  simp only [degree, Nat.cast_pow, Real.log_pow, Real.norm_eq_abs, Nat.abs_cast]
  calc
    _ ≤ (count b r j : ℝ) * (ε * Real.log (window b r j : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hy
    _ = ε * ((count b r j : ℝ) * Real.log (window b r j : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

theorem r_isLittleO_log_degree {b : ℕ} (hb : 0 < b) (j : ℕ) :
    (fun r : ℕ => (r : ℝ)) =o[atTop]
      (fun r => Real.log (degree b r j : ℝ)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1,
    isLittleO_iff.1 (count_isLittleO_log_degree hb j) hε] with r hr he
  refine le_trans ?_ he
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  have h : r ≤ count b r j := by
    simpa [count] using Nat.pow_le_pow_right hr (show 1 ≤ step b j from step_pos hb j)
  exact_mod_cast h

end Q484.Scales
