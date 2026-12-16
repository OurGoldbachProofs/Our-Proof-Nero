import Q484.PositiveSection.LetterLocalCost

namespace Q484.PositiveSection
open Q484.AddChange

theorem letterOtherCost (bits D a b J n k m₀ : ℕ) (B δ r M₁ Hf Ha G : ℝ)
    (hb : 0 < b) (hf : G ≤ Hf) (ha : 0 ≤ Ha) (hB : 0 ≤ B)
    (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁) :
    (Real.log (((2 ^ bits * b ^ J * J.factorial : ℕ) : ℝ)) +
      ((D + a * J : ℕ) : ℝ) * G) / Real.log 2 ≤
      letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha / Real.log 2 := by
  have hj : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hfac : Real.log (J.factorial : ℝ) ≤ J * Real.log J := by
    rw [← Real.log_pow]
    exact Real.log_le_log hj (by exact_mod_cast Nat.factorial_le_pow J)
  have harch := letterArchCost_nonneg D J bits n k m₀ B δ r M₁ hB hr hr' hM
  have hfin := mul_le_mul_of_nonneg_left hf (show 0 ≤ (D : ℝ) + a * (J : ℝ) by positivity)
  have hrest := mul_nonneg (show 0 ≤ (D : ℝ) + J * (m₀ : ℝ) by positivity) ha
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  push_cast
  rw [Real.log_mul (by positivity) hj.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  unfold letterCost
  linarith only [hfac, harch, hfin, hrest]

end Q484.PositiveSection
