import Mathlib

namespace Q484.Local
open Filter

theorem mixRatesBudget_of_two_le {r : ℝ} (hr : 2 ≤ r)
    (w W : ℝ) (hw : 0 ≤ w) (hW : w * r ^ 5 = W)
    (t : ℕ) (ht : t ≤ ⌈r⌉₊ ^ 2) :
    (2 : ℝ)^w * (2 : ℝ)^w * ((2 : ℝ)^w)^t ≤ (2 : ℝ)^W ∧
      w * Real.log 2 + t * (w * Real.log 2) ≤ W * Real.log 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hc : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have ht' : (t : ℝ) ≤ (⌈r⌉₊ : ℝ) ^ 2 := by exact_mod_cast ht
  have h3 : (2 : ℝ) ^ 3 ≤ r ^ 3 := by gcongr
  have h : 2 + (t : ℝ) ≤ r ^ 5 := by
    have hs := ht'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg r), sq_nonneg (r - 2)]
  have he : w + w + w * (t : ℝ) ≤ W := by
    linarith only [mul_le_mul_of_nonneg_left h hw, hW]
  constructor
  · rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  · have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right he hl, mul_nonneg hw hl]

theorem mixRatesBudget :
    ∀ᶠ r : ℝ in atTop, ∀ w W : ℝ, 0 ≤ w → w * r ^ 5 = W →
      ∀ t : ℕ, t ≤ ⌈r⌉₊ ^ 2 →
        (2 : ℝ)^w * (2 : ℝ)^w * ((2 : ℝ)^w)^t ≤ (2 : ℝ)^W ∧
        w * Real.log 2 + t * (w * Real.log 2) ≤ W * Real.log 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
  exact mixRatesBudget_of_two_le hr

end Q484.Local
