import Mathlib

namespace Q484.PositiveSection

theorem letterBitsUpper (D k w M : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ((D*(k+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 : ℕ) : ℝ) ≤
      (D : ℝ)*(k+w*(2*R+1)) + M + 2 := by
  have hr := lt_of_lt_of_le zero_lt_one hR
  have htwo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hp : 0 < Real.log 2 := by linarith
  have hl : 0 ≤ Real.logb 2 R := div_nonneg (Real.log_nonneg hR) hp.le
  have hu : Real.logb 2 R ≤ 2*R := by
    rw [Real.logb, div_le_iff₀ hp]
    nlinarith [Real.log_le_sub_one_of_pos hr, mul_le_mul_of_nonneg_left htwo hr.le]
  have hc : (⌈Real.logb 2 R⌉₊ : ℝ) ≤ 2*R+1 :=
    (Nat.ceil_lt_add_one hl).le.trans (add_le_add hu le_rfl)
  have hm : ((M/2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) w)
  have hd := mul_le_mul_of_nonneg_left
    (show (k : ℝ) + w * (⌈Real.logb 2 R⌉₊ : ℝ) ≤ k + w * (2*R+1) by linarith)
    (Nat.cast_nonneg (α := ℝ) D)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  linarith

theorem letterBitsLinear (d k w M : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ((d*(M+1)*(k+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 : ℕ) : ℝ) ≤
      ((d : ℝ)*(k+3*w)+3)*((M : ℝ)+1)*R := by
  refine (letterBitsUpper (d*(M+1)) k w M hR).trans ?_
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hw : (k : ℝ) + w*(2*R+1) ≤ (k+3*(w : ℝ))*R := by
    linarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) w)]
  have hd := mul_le_mul_of_nonneg_left hw
    (show (0 : ℝ) ≤ d*((M : ℝ)+1) by positivity)
  have hm := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ (M : ℝ)+1 by positivity)
  linarith only [hd, hm, Nat.cast_nonneg (α := ℝ) M]

end Q484.PositiveSection
