import Mathlib

open Filter

namespace Q484.Scales

theorem eventually_groups (b k : ℕ) (hb : 0 < b) (hk : 0 < k)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop,
      (((r : ℝ) ^ (4*b*k)) ^ (r^k : ℕ)) ^ (-(1 / (b : ℝ)) / 2) ≤
        (c / ((↑(r^k : ℕ) : ℝ) * Real.log ((r : ℝ) ^ (4*b*k)))) ^ (r^k : ℕ) := by
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((2 * (↑(4*b*k : ℕ) : ℝ) / c)^2))
  filter_upwards [eventually_ge_atTop 2, hlarge] with r hr h
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0 : ℝ) < r := by linarith
  have hs : 2 * (↑(4*b*k : ℕ) : ℝ) / c ≤ Real.sqrt r := by
    have hh := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by positivity)] at hh
    exact hh
  have hlog : Real.log r ≤ 2 * Real.sqrt r := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hr0)
    rw [Real.log_sqrt hr0.le] at hh
    linarith
  have hpow : (r : ℝ) ≤ (r : ℝ)^k := by
    simpa using pow_le_pow_right₀ hr1.le (show 1 ≤ k from hk)
  have hbound : Real.log ((r : ℝ) ^ (4*b*k)) ≤ c * (r : ℝ)^k := by
    rw [Real.log_pow]
    calc
      _ ≤ (↑(4*b*k : ℕ) : ℝ) * (2 * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * (↑(4*b*k : ℕ) : ℝ) * Real.sqrt r := by ring
      _ ≤ (Real.sqrt r * c) * Real.sqrt r :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hs) (by positivity)
      _ = c * r := by rw [mul_right_comm, Real.mul_self_sqrt hr0.le, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc.le
  have hpos : 0 < Real.log ((r : ℝ) ^ (4*b*k)) :=
    Real.log_pos (one_lt_pow₀ hr1 (by positivity))
  have hbase : ((r : ℝ)^k * (r : ℝ)^k)⁻¹ ≤
      c / ((r : ℝ)^k * Real.log ((r : ℝ) ^ (4*b*k))) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (r : ℝ)^k)).trans
      (by apply le_of_eq; ring)
  rw [Nat.cast_pow, neg_div, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul hr0.le]
  have he : (↑(4*b*k : ℕ) : ℝ) * ((↑(r^k : ℕ) : ℝ) * (1 / (b : ℝ) / 2)) =
      (↑((k+k)*(r^k) : ℕ) : ℝ) := by
    have hb' : (b : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    <;> ring
  rw [he, Real.rpow_natCast, pow_mul, pow_add, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hbase _

end Q484.Scales
