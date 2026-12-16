import Q484.Scales.LogScale

namespace Q484.PositiveSection
open Filter Q484.Scales

theorem letterBallBudget (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, let R := smoothR m
    ∀ (T : ℕ) (H ball : ℝ), (T:ℝ) ≤ 4 * R^62 → H ≤ (m:ℝ)*R^(C+4) →
    ball ≤ (m:ℝ)*R^(C+4) →
    ball + T*H ≤ (⌈(m:ℝ)*R^(C+100)⌉₊:ℝ) * Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (5 / Real.log 2))] with m hR hr
  intro R T H ball hT hH hb
  change 1 ≤ R at hR
  change 5 / Real.log 2 ≤ R at hr
  have hn := zero_le_one.trans hR
  have hp : 0 ≤ (m:ℝ)*R^(C+4) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) T)
  have hmul' := mul_le_mul_of_nonneg_right hT hp
  have hs := mul_le_mul_of_nonneg_left (one_le_pow₀ hR (n := 62)) hp
  have h5 := (div_le_iff₀ h₂).mp (hr.trans (le_self_pow₀ hR (by decide : (34:ℕ) ≠ 0)))
  calc
    _ ≤ (m:ℝ)*R^(C+4)*R^62 * 5 := by linarith only [hb,hmul,hmul',hs]
    _ ≤ (m:ℝ)*R^(C+4)*R^62 * (R^34 * Real.log 2) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (m:ℝ)*R^(C+100) * Real.log 2 := by
      rw [show C+100 = C+4+62+34 by omega, pow_add R (C+4+62) 34, pow_add R (C+4) 62]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h₂.le

end Q484.PositiveSection
