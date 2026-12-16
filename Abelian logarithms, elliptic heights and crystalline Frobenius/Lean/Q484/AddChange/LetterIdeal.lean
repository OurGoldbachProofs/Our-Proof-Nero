import Q484.Readout.JetLogCost

namespace Q484.AddChange
open Q484.Smooth Q484.Readout
open scoped NumberField

variable {L : Type} [Field L] [NumberField L]

/-- The denominator on a single row of weightedCharacter. -/
noncomputable abbrev letterIdeal (I : Ideal (𝓞 L)) (bits D a b₀ J : ℕ) : Ideal (𝓞 L) :=
  Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
    (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)

theorem letterIdeal_bounds {I : Ideal (𝓞 L)} {H : ℝ}
    (hI : I ≠ ⊥) (hH : normalizedLogNorm I ≤ H)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    letterIdeal I bits D a b₀ J ≠ ⊥ ∧
    normalizedLogNorm (letterIdeal I bits D a b₀ J) ≤
      bits * Real.log 2 + (D + (a : ℝ) * J) * H +
        J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ) := by
  refine ⟨actualGridLetter_ne_bot hI bits D a b₀ J hb,
    (actualGridLetter_logNorm_le hI bits D a b₀ J hb).trans ?_⟩
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hH (by positivity))) le_rfl) le_rfl

end Q484.AddChange
