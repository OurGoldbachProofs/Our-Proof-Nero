import Q484.Readout.JetLogCost

namespace Q484.Local
open Q484.Smooth Q484.Readout
open scoped NumberField

theorem letterRowCost {L X Y : Type} [Field L] [NumberField L]
    (I : X → Ideal (𝓞 L)) (hi : ∀ x, I x ≠ ⊥) (H : ℝ) (N : ℕ)
    (hn : ∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) (row : Y → X) (U : Matrix Y Y L)
    (hc : ∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      ((I (row y))^D * ((I (row y))^a * Ideal.span {(b₀ : 𝓞 L)})^J *
        factorialIdeal J)) (U y x)) :
    ∃ den : X → Ideal (𝓞 L), (∀ x, den x ≠ ⊥) ∧
      (∀ x, normalizedLogNorm (den x) ≤
        bits * Real.log 2 + (D + (a : ℝ) * J) * (H * (1 + Real.log N) + Real.log N) +
          J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ)) ∧
      ∀ y x, IdealClears (den (row y)) (U y x) := by
  refine ⟨fun x => Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
    ((I x)^D * ((I x)^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J),
    fun x => actualGridLetter_ne_bot (hi x) bits D a b₀ J hb, ?_, hc⟩
  intro x
  exact (actualGridLetter_logNorm_le (hi x) bits D a b₀ J hb).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hn x) (by positivity))) le_rfl) le_rfl)

end Q484.Local
