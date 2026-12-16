import Q484.Readout.JetLogCost

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField
variable {L : Type} [Field L] [NumberField L] {I₀ : Ideal (𝓞 L)}

theorem chartGridDen_logNorm (hi : I₀ ≠ ⊥) (N : ℕ) [NeZero N] :
    normalizedLogNorm (I₀ * Ideal.span {(N : 𝓞 L)}) =
      normalizedLogNorm I₀ + Real.log (N : ℝ) := by
  have hn : Ideal.span {(N : 𝓞 L)} ≠ ⊥ := natCast_span_ne_bot (NeZero.pos N)
  have h {A : Ideal (𝓞 L)} (ha : A ≠ ⊥) : (Ideal.absNorm A : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
  rw [← normalizedLogNorm_natCast (K := L) N]
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul (h hi) (h hn), add_div]

/-- The grid denominator in finiteCharacterLetter includes the affine label N. -/
theorem finiteCharacterLetter_cost (hi : I₀ ≠ ⊥) (N : ℕ) [NeZero N]
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    let I := I₀ * Ideal.span {(N : 𝓞 L)}
    let den := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)
    den ≠ ⊥ ∧
    normalizedLogNorm den =
      bits * Real.log 2 + (D + (a : ℝ) * J) * (normalizedLogNorm I₀ + Real.log (N : ℝ)) +
      J * Real.log (b₀ : ℝ) + Real.log (J.factorial : ℝ) ∧
    normalizedLogNorm den ≤
      bits * Real.log 2 + (D + (a : ℝ) * J) * (normalizedLogNorm I₀ + Real.log (N : ℝ)) +
      J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ) := by
  intro I den
  have hn : Ideal.span {(N : 𝓞 L)} ≠ 0 := natCast_span_ne_bot (NeZero.pos N)
  have hI : I ≠ ⊥ := mul_ne_zero (show I₀ ≠ 0 from hi) hn
  have hlog : normalizedLogNorm I = normalizedLogNorm I₀ + Real.log (N : ℝ) :=
    chartGridDen_logNorm hi N
  rw [← hlog]
  exact ⟨actualGridLetter_ne_bot hI bits D a b₀ J hb,
    actualGridLetter_logNorm hI bits D a b₀ J hb,
    actualGridLetter_logNorm_le hI bits D a b₀ J hb⟩

end Q484.Readout
