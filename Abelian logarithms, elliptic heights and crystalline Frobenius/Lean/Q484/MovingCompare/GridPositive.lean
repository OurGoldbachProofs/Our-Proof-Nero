import Q484.Scales.Dyadic
import Q484.Scales.Absorption

namespace Q484.MovingCompare
open Q484.Scales Filter Real
theorem grid_positive {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, 0 < gridS k (m i) := by
  filter_upwards [scale.absorb k 2 0 20 zero_lt_one,
    (scale.D_m 1 (by exact_mod_cast hk : 0 < (k:ℝ))).bound zero_lt_one]
    with i ha hd
  simp only [Real.rpow_one, Real.rpow_natCast, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)] at hd
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at ha
  have hx : 2 ≤ (m i:ℝ)^k / smoothR (m i)^20 := by
    apply (le_div_iff₀ (pow_pos (smoothR_pos _) 20)).mpr
    rw [← Real.rpow_natCast (smoothR (m i)) 20, Nat.cast_ofNat]
    exact ha.trans hd
  change 1 ≤ ⌊Real.logb 2 ((m i:ℝ)^k / smoothR (m i)^20)⌋₊
  apply Nat.le_floor
  rw [Real.logb,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),Nat.cast_one,one_mul]
  exact log_le_log (by norm_num) hx

end Q484.MovingCompare

