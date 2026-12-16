import Mathlib

namespace Q484.Quant

private theorem stationExponentGap {x : ℝ} (hx : 8 ≤ x) :
    x^110 + (x^100 + -(x^400) + x^100) ≤ -(x^390) := by
  have hx1 : 1 ≤ x := by linarith
  have ha : x^100 ≤ x^390 := pow_le_pow_right₀ hx1 (by decide)
  have hb : x^110 ≤ x^390 := pow_le_pow_right₀ hx1 (by decide)
  have hc : 4 * x^390 ≤ x^400 := by
    rw [show (400 : ℕ) = 10 + 390 by decide, pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : x^1 ≤ x^10 := pow_le_pow_right₀ hx1 (by decide)
    rw [pow_one] at h
    linarith only [hx, h]
  linarith only [ha, hb, hc]

theorem stationOriginalGap {U t : ℕ} {rows ε : ℝ} (hu : 8 ≤ U)
    (ht : t = U^100) (hr0 : 0 ≤ rows) (hr : rows ≤ (2 : ℝ)^((U : ℝ)^110))
    (he0 : 0 ≤ ε) (he : ε ≤ (2 : ℝ)^(-((U : ℝ)^400))) :
    rows * ((t : ℝ) * ε * (1 + ε)^t) ≤ (2 : ℝ)^(-((U : ℝ)^390)) := by
  have he1 : ε ≤ 1 := he.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (neg_nonpos.mpr (by positivity)))
  have hb : (1 + ε)^t ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [he1]) _
  have ht' : (t : ℝ) ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ (2 : ℝ)^((U : ℝ)^110) * ((2 : ℝ)^(t : ℝ) *
        (2 : ℝ)^(-((U : ℝ)^400)) * (2 : ℝ)^(t : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul ht' he he0 (by positivity)) hb
          (by positivity) (by positivity)) hr0 |>.trans
            (mul_le_mul_of_nonneg_right hr (by positivity))
    _ ≤ _ := by
      rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [ht, Nat.cast_pow]
      exact stationExponentGap (by exact_mod_cast hu)

end Q484.Quant
