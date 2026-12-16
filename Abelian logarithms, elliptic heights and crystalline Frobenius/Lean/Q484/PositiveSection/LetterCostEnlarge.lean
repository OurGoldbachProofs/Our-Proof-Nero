import Q484.AddChange.LetterEnvelope

namespace Q484.PositiveSection
open Q484.AddChange

theorem letterCostMono (bits D a b J n k m₀ : ℕ) (B δ r M₁ Hf Ha Hf' Ha' : ℝ)
    (hf : Hf ≤ Hf') (ha : Ha ≤ Ha') :
    letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha ≤
      letterCost bits D a b J n k m₀ B δ r M₁ Hf' Ha' := by
  unfold letterCost
  gcongr

theorem letterCostEnlarge (bits D a b J n k m₀ : ℕ) (B δ r M₁ Hf Ha L : ℝ)
    (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁)
    (hl : 1 ≤ L) (hf : Hf ≤ L) (ha : Ha ≤ L) :
    letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha ≤
      L * letterCost bits D a b J n k m₀ B δ r M₁ 1 1 := by
  have hlog (i : ℕ) : 0 ≤ Real.log (i : ℝ) := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · simp [hi]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ i from hi))
  have harch := letterArchCost_nonneg D J bits n k m₀ B δ r M₁ hB hr hr' hM
  have hconst : 0 ≤ (bits : ℝ) * Real.log 2 + J * Real.log (b : ℝ) +
      J * Real.log (J : ℝ) + letterArchCost D J bits n k m₀ B δ r M₁ :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (hlog b)))
      (mul_nonneg (Nat.cast_nonneg _) (hlog J))) harch
  refine (letterCostMono bits D a b J n k m₀ B δ r M₁ Hf Ha L L hf ha).trans ?_
  unfold letterCost
  linarith only [mul_nonneg (sub_nonneg.mpr hl) hconst]

end Q484.PositiveSection
