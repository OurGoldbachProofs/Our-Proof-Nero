import Q484.AddChange.LetterEnvelope

namespace Q484.PositiveSection
open Q484.AddChange

theorem letterLocalCost (bits D a b J n k m₀ : ℕ) (B δ r M₁ Hf Ha f A : ℝ)
    (hf : f ≤ Hf) (ha : A ≤ Ha) :
    (((D:ℝ) + a * (J:ℝ)) * f + J * Real.log b + J * Real.log J) / Real.log 2 + bits +
      (letterArchCost D J bits n k m₀ B δ r M₁ + ((D:ℝ)+J*m₀)*A) / Real.log 2 ≤
    letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ (D:ℝ) + a * (J:ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (D:ℝ) + J * (m₀:ℝ) by positivity)
  unfold letterCost
  field_simp
  linarith only [h₁,h₃]

end Q484.PositiveSection
