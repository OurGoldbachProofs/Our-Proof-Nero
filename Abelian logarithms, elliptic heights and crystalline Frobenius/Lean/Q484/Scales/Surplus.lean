import Mathlib

open Filter

namespace Q484.Scales

/-- An explicit threshold for absorbing a linear loss in the prime count. -/
theorem surplus_of_threshold (b k r : ℕ) (hb : 0 < b) (hk : 0 < k)
    (c : ℝ) (hc : 0 < c) (hr : 1 < (r : ℝ))
    (hsize : 2 * c * ((4 * b * k : ℕ) : ℝ) ≤ (r : ℝ)) :
    c * (1 + (r : ℝ) ^ k) ≤
      (r : ℝ) ^ (4 * b * k) / Real.log ((r : ℝ) ^ (4 * b * k)) := by
  have hp : 0 < (r : ℝ) := by linarith
  have ht : 1 ≤ (r : ℝ) ^ k := one_le_pow₀ hr.le
  have he : k + 1 + 1 ≤ 4 * b * k := by
    have h := Nat.mul_le_mul_right k (show 4 ≤ 4 * b by omega)
    omega
  rw [Real.log_pow]
  apply (le_div_iff₀ (mul_pos (by positivity) (Real.log_pos hr))).2
  calc
    _ ≤ c * (2 * (r : ℝ) ^ k) * (((4 * b * k : ℕ) : ℝ) * r) := by
      apply mul_le_mul _ _ (mul_nonneg (by positivity) (Real.log_pos hr).le)
        (by positivity)
      · exact mul_le_mul_of_nonneg_left (by linarith) hc.le
      · exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos hp).trans (by linarith)) (by positivity)
    _ = (r : ℝ) ^ k * r * (2 * c * ((4 * b * k : ℕ) : ℝ)) := by ring
    _ ≤ (r : ℝ) ^ k * r * r := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (r : ℝ) ^ (k + 1 + 1) := by rw [pow_succ, pow_succ]
    _ ≤ (r : ℝ) ^ (4 * b * k) := pow_le_pow_right₀ hr.le he

theorem eventually_surplus (b k : ℕ) (hb : 0 < b) (hk : 0 < k)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, c * (1 + (r : ℝ) ^ k) ≤
      (r : ℝ) ^ (4 * b * k) / Real.log ((r : ℝ) ^ (4 * b * k)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 * c * ((4 * b * k : ℕ) : ℝ)))
  filter_upwards [eventually_ge_atTop n] with r hr
  have h := hn.trans_le (show (n : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)
  exact surplus_of_threshold b k r hb hk c hc ((le_max_left _ _).trans_lt h)
    ((le_max_right _ _).trans h.le)

end Q484.Scales
