import Mathlib

namespace Q484.Scales

open Filter Asymptotics

theorem time_eq (r b k : ℕ) (hb : 0 < b) :
    ((r ^ k : ℕ) : ℝ) =
      ((r : ℝ) ^ (4 * b * k)) ^ ((1 / (b : ℝ)) / 4) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) (4 * b * k),
    ← Real.rpow_mul (Nat.cast_nonneg r), ← Real.rpow_natCast (r : ℝ) k]
  congr 1
  push_cast
  field_simp

theorem delta_le_time (r b k : ℕ) (hr : 1 ≤ r) (hb : 0 < b) :
    ((r : ℝ) ^ (4 * b * k)) ^ ((1 / (b : ℝ)) / 100) ≤ ((r ^ k : ℕ) : ℝ) := by
  rw [time_eq r b k hb]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by exact_mod_cast hr))
  have : 0 ≤ 1 / (b : ℝ) := by positivity
  linarith

theorem delta_isLittleO_log_time (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    (fun r : ℕ => ((r : ℝ) ^ (4 * b * k)) ^ ((1 / (b : ℝ)) / 100))
      =o[atTop] (fun r : ℕ => Real.log (((r : ℝ) ^ (4 * b * k)) ^ (r ^ k))) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have hl : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, tendsto_atTop.1 hl (1 / ε)] with r hr he
  have hn : (1 : ℝ) ≤ ((4 * b * k : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4 * b * k from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hy : 1 ≤ ε * Real.log ((r : ℝ) ^ (4 * b * k)) := by
    rw [Real.log_pow, mul_comm ε]
    apply (div_le_iff₀ hε).mp
    exact he.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 1 / ε).trans he) hn)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  refine (delta_le_time r b k hr hb).trans ?_
  rw [Real.log_pow]
  calc
    _ ≤ ((r ^ k : ℕ) : ℝ) * (ε * Real.log ((r : ℝ) ^ (4 * b * k))) :=
      le_mul_of_one_le_right (by positivity) hy
    _ = ε * (((r ^ k : ℕ) : ℝ) * Real.log ((r : ℝ) ^ (4 * b * k))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

end Q484.Scales
