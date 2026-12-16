import Q484.Upper.DigitEnvelope

namespace Q484.Upper

/-- Taking n = k₁ * (3 * 2^k₁) supplies the letter error in assembleActual. -/
theorem actualError {X : Type*} [Fintype X] {n U : ℕ} {B₃ δ₁ δ₂ W P' : ℝ}
    (hd₁ : Fintype.card X ≤ 2^(U/2)) (hn : n ≤ U)
    (hB₃ : 1 ≤ B₃) (hδ₂ : 0 ≤ δ₂) (hB : B₃ + δ₂ ≤ (2 : ℝ)^W)
    (hsmall : δ₂ ≤ (2 : ℝ)^(-P' - (((U/2 : ℕ) : ℝ) + 1 + W) * (U : ℝ)))
    (hlarge : (2 : ℝ)^(-P') ≤ δ₁) :
    (Fintype.card X : ℝ)^n * ((n+1 : ℕ) : ℝ) * (B₃ + δ₂)^n * δ₂ ≤ δ₁ := by
  have h := digitAmplification hd₁ hn (hB₃.trans (le_add_of_nonneg_right hδ₂)) hB
  refine (mul_le_mul h hsmall hδ₂ (by positivity)).trans ?_
  rw [mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
  exact hlarge

end Q484.Upper
