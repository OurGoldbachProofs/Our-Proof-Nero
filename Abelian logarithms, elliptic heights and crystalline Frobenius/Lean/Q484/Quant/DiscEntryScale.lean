import Q484.Scales.IntegerGrid

namespace Q484.Quant
open Filter Q484.Scales

theorem disc_entry_scale {m D : ℕ → ℕ} (h : PaperScale m D) (a c : ℝ) :
    ∀ᶠ i in atTop,
      (2:ℝ)^(precision a (m i) (D i) * smoothR (m i)^c) +
        2 / (2:ℝ)^((m i)^7) ≤ (2:ℝ)^((m i)^4) := by
  filter_upwards [h.shifted_precision a c, h.m_top.eventually (eventually_ge_atTop 1)]
    with i hi hm
  let n := ⌈precision a (m i) (D i) * smoothR (m i)^c⌉₊
  have hp : (2:ℝ)^(precision a (m i) (D i) * smoothR (m i)^c) ≤ (2:ℝ)^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hd : (2:ℝ) ≤ (2:ℝ)^((m i)^7) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show 1 ≤ (m i)^7 from one_le_pow₀ hm)
  have he : 2 / (2:ℝ)^((m i)^7) ≤ 1 := (div_le_one (by positivity)).mpr hd
  calc
    _ ≤ (2:ℝ)^n + (2:ℝ)^n := add_le_add hp (he.trans (one_le_pow₀ (by norm_num)))
    _ = (2:ℝ)^(n+1) := by rw [pow_succ, mul_two]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hi.trans (Nat.pow_le_pow_right hm (by decide)))

end Q484.Quant
