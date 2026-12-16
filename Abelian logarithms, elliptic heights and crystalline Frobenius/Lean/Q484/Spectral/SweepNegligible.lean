import Mathlib

namespace Q484.Spectral
open Filter Real

private theorem sweep_log_bound {x c y : ℝ} (k : ℕ) (hx : 1 ≤ x)
    (hc : 1 ≤ c) (hy : 1 ≤ y) (h : y ≤ c * x ^ k) :
    log y ≤ (c + k) * x := by
  have xp : 0 < x := by linarith
  have cp : 0 < c := by linarith
  refine (log_le_log (by linarith : 0 < y) h).trans ?_
  rw [log_mul cp.ne' (pow_pos xp k).ne', log_pow, add_mul]
  exact add_le_add ((log_le_sub_one_of_pos cp).trans (by nlinarith))
    (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos xp).trans (by linarith))
      (Nat.cast_nonneg _))

private theorem sweep_ratio_zero (r : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ R : ℕ, 1 ≤ (R : ℝ) → 0 ≤ f R ∧ f R ≤ C * R ^ (r+1)) :
    Tendsto (fun R : ℕ => f R / (R : ℝ) ^ (r+2)) atTop (nhds 0) := by
  have ht : Tendsto (fun R : ℕ => C / (R : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact div_nonneg (h R (by exact_mod_cast hR)).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hx : 1 ≤ (R : ℝ) := by exact_mod_cast hR
    have hp : 0 < (R : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) hp, pow_succ _ (r+1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h R hx).2 hp.le

/-- Appendix B. The logarithm of the number of multiplicity patterns
divided by N = R^(r+2) vanishes for each fixed r. -/
theorem sweep_patterns_negligible (r : ℕ) :
    Tendsto (fun R : ℕ =>
      log (((R : ℝ)^3 + 1) ^ (3 * R^r)) / (R : ℝ) ^ (r+2)) atTop (nhds 0) := by
  refine sweep_ratio_zero r (fun R => log (((R : ℝ)^3 + 1) ^ (3 * R^r))) 15 ?_
  intro R hx
  have h₃ : 1 ≤ (R : ℝ)^3 := one_le_pow₀ hx
  rw [log_pow]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))
  · have hb := sweep_log_bound 3 hx (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 ≤ (R : ℝ)^3 + 1) (by linarith)
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (3 * R^r))).trans ?_
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Appendix B. The denominator exponent is b n with n = R^(r+3). -/
theorem sweep_denominator_negligible (r b : ℕ) :
    Tendsto (fun R : ℕ =>
      log (2 + (b : ℝ) * R ^ (r+3)) / (R : ℝ) ^ (r+2)) atTop (nhds 0) := by
  refine sweep_ratio_zero r (fun R => log (2 + (b : ℝ) * R ^ (r+3)))
    (2 + (b : ℝ) + ((r+3 : ℕ) : ℝ)) ?_
  intro R hx
  have hy : 1 ≤ 2 + (b : ℝ) * R ^ (r+3) := by
    have : 0 ≤ (b : ℝ) * R ^ (r+3) := by positivity
    linarith
  refine ⟨log_nonneg hy, (sweep_log_bound (r+3) hx
    (by linarith [Nat.cast_nonneg (α := ℝ) b] : 1 ≤ 2 + (b : ℝ)) hy ?_).trans ?_⟩
  · nlinarith [one_le_pow₀ (n := r+3) hx]
  · exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by omega)) (by positivity)

end Q484.Spectral
