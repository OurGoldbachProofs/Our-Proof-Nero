import Mathlib

namespace Q484.Scales

open Filter Asymptotics

theorem sq_y_littleO_log_m {b k C K : ℕ} (hK : 0 < K) (hC : 8 * b * k < C) :
    (fun r : ℕ => ((r ^ (4 * b * k) : ℕ) : ℝ) ^ 2) =o[atTop]
      (fun r : ℕ => Real.log (((2 ^ (r ^ C)) ^ K : ℕ) : ℝ)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < ε * K * Real.log 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * K * Real.log 2))
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with r hr hr1
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hmul := (div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr hr))
  simp only [Real.norm_eq_abs, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_mul]
  calc
    (r : ℝ) ^ (4 * b * k * 2) ≤
        (r : ℝ) ^ (4 * b * k * 2) * (r * (ε * K * Real.log 2)) :=
      le_mul_of_one_le_right (by positivity) hmul.le
    _ = (r : ℝ) ^ (4 * b * k * 2 + 1) * (ε * K * Real.log 2) := by
      rw [pow_succ, ← mul_assoc]
    _ ≤ (r : ℝ) ^ C * (ε * K * Real.log 2) := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      apply pow_le_pow_right₀ hr'
      rw [show 4 * b * k * 2 = 8 * b * k by ring]
      exact hC
    _ = _ := by ring

theorem log_y_pow_t_littleO_log_m {b k C K : ℕ} (hb : 0 < b) (hK : 0 < K)
    (hC : 8 * b * k < C) :
    (fun r : ℕ => Real.log (((r ^ (4 * b * k)) ^ (r ^ k) : ℕ) : ℝ)) =o[atTop]
      (fun r : ℕ => Real.log (((2 ^ (r ^ C)) ^ K : ℕ) : ℝ)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [(sq_y_littleO_log_m hK hC).def hε, eventually_ge_atTop 1] with r h hr
  refine le_trans ?_ h
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hy : (1 : ℝ) ≤ (r : ℝ) ^ (4 * b * k) := one_le_pow₀ hr'
  have ht : (r : ℝ) ^ k ≤ (r : ℝ) ^ (4 * b * k) :=
    pow_le_pow_right₀ hr' (by simpa using Nat.mul_le_mul_right k (show 1 ≤ 4 * b by omega))
  simp only [Real.norm_eq_abs, Nat.cast_pow]
  rw [abs_of_nonneg (Real.log_nonneg (one_le_pow₀ hy)), abs_of_nonneg (sq_nonneg _),
    Real.log_pow, Nat.cast_pow, sq]
  exact mul_le_mul ht ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy)).trans
    (sub_le_self _ zero_le_one)) (Real.log_nonneg hy) (zero_le_one.trans hy)

end Q484.Scales
