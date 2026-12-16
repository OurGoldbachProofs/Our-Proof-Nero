import Mathlib

namespace Q484.Smooth

/-- Write R = x³. The floor in the cosine exponent costs at most one. -/
theorem cosine_tail_budget {x : ℝ} (hx : 1024 ≤ x) :
    1 ≤ ⌊x ^ 3 / 2⌋₊ ∧
    8 * Real.sqrt (⌊x ^ 3 / 2⌋₊ : ℝ) *
      Real.exp (-(4 * (1 / x) ^ 2) * (⌊x ^ 3 / 2⌋₊ : ℝ)) ≤
      Real.exp (-x / 2) := by
  have hp : 0 < x := by linarith
  have hc : 8 ≤ x ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : 2 ≤ x) 3
    norm_num at h
    exact h
  let n := ⌊x ^ 3 / 2⌋₊
  have hlow : x ^ 3 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhigh : (n : ℝ) ≤ x ^ 3 / 2 := Nat.floor_le (by positivity)
  have hn : (1 : ℝ) ≤ n := by linarith
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from hn), ?_⟩
  have hs : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
  have hcoef : 8 * Real.sqrt n ≤ Real.exp x := by
    calc
      _ ≤ 4 * x ^ 3 := by linarith
      _ ≤ (x / 4) ^ 4 := by
        linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ 3 by positivity)]
      _ ≤ Real.exp (x / 4) ^ 4 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (x / 4)]) 4
      _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  refine (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  change x + -(4 * (1 / x) ^ 2) * (n : ℝ) ≤ -x / 2
  field_simp
  linarith

end Q484.Smooth
