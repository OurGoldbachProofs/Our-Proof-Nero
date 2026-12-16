import Q484.Quant.Absorb

namespace Q484.Quant

/-- Transfer the logarithmic measure through a norm with a bounded number
of conjugates. The same constant works for every coefficient field. -/
theorem transfer_cost {C E B : ℝ} (hC : 0 < C) (hE : 0 < E) (hB : 1 ≤ B)
    (D d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ H F G : ℝ, 2 ≤ H → 0 ≤ F → 0 < G →
      G ≤ F * B ^ d →
      -Real.log G ≤ (2 : ℝ) ^ (C * Real.log (H ^ (D + 1)) ^ E) →
      0 < F ∧ -Real.log F ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  have hp := zero_lt_one.trans_le hB
  obtain ⟨A,hA,h⟩ := absorb_height hC (show 0 < ((D + 1 : ℕ) : ℝ) by positivity)
    (show 0 < 1 + Real.log (B ^ d) by
      exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (one_le_pow₀ hB))) hE
  refine ⟨A,hA,?_⟩
  intro H F G hH hF hG hm hg
  have hf : 0 < F := by
    by_contra! hn
    rw [le_antisymm hn hF, zero_mul] at hm
    exact hG.not_ge hm
  have hH' : 2 ≤ H ^ (D + 1) := by
    rw [pow_succ]
    exact hH.trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith : 1 ≤ H)))
  have hh := h H (H ^ (D + 1)) hH hH' (by rw [Real.rpow_natCast])
  have hl := Real.log_le_log hG hm
  rw [Real.log_mul hf.ne' (pow_pos hp _).ne'] at hl
  exact ⟨hf, by linarith⟩

end Q484.Quant
