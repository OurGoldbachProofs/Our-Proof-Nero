import Q484.PositiveSection.LetterAbsorb

namespace Q484.PositiveSection
open Filter Q484.Scales

theorem letterIncidenceScale (g k j : ℕ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, let R := smoothR m;
      ∀ T : ℕ, (T : ℝ) ≤ 4 * R^62 →
        H * (1 + Real.log ((m^k : ℕ) : ℝ)) + (j : ℝ) * T.choose (g+1) * C ≤
          R^(62*(g+1)+4) - Real.log ((m^k : ℕ) : ℝ) := by
  filter_upwards [letterLogSmooth, smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop
      (H * (1 + (k : ℝ)) + (j : ℝ) * 4^(g+1) * C + k))] with m hl hr ha
  dsimp only
  intro T ht
  rw [Nat.cast_pow, Real.log_pow, le_sub_iff_add_le, pow_add]
  have hp := smoothR_pos m
  have hr' : smoothR m ≤ smoothR m ^ (62*(g+1)) := by
    simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ 62*(g+1) by omega)
  have hk := mul_le_mul_of_nonneg_left (hl.trans hr') (Nat.cast_nonneg (α := ℝ) k)
  have hb : (T.choose (g+1) : ℝ) ≤ 4^(g+1) * smoothR m ^ (62*(g+1)) := by
    calc
      _ ≤ (T : ℝ)^(g+1) := by exact_mod_cast Nat.choose_le_pow T (g+1)
      _ ≤ (4 * smoothR m^62)^(g+1) := pow_le_pow_left₀ (by positivity) ht _
      _ = _ := by rw [mul_pow, pow_mul]
  calc
    _ ≤ H * ((1 + (k : ℝ)) * smoothR m ^ (62*(g+1))) +
        (j : ℝ) * (4^(g+1) * smoothR m ^ (62*(g+1))) * C +
        (k : ℝ) * smoothR m ^ (62*(g+1)) := by
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hH)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hC)) hk
      rw [add_mul, one_mul]
      exact add_le_add (hr.trans hr') hk
    _ = smoothR m ^ (62*(g+1)) * (H * (1 + (k : ℝ)) + (j : ℝ) * 4^(g+1) * C + k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ha.trans (by simpa using pow_le_pow_right₀ hr (show 1 ≤ (4 : ℕ) by decide)))
      (by positivity)

end Q484.PositiveSection
