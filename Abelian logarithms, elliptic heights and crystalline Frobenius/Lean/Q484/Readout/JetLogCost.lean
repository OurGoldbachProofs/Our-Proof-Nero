import Q484.Readout.JetClears

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField
variable {L : Type} [Field L] [NumberField L]

private theorem jetNorm_mul {I J : Ideal (𝓞 L)} (hi : I ≠ 0) (hj : J ≠ 0) :
    normalizedLogNorm (I * J) = normalizedLogNorm I + normalizedLogNorm J := by
  have hn {A : Ideal (𝓞 L)} (h : A ≠ 0) : (Ideal.absNorm A : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul (hn hi) (hn hj), add_div]

private theorem jetNorm_pow (I : Ideal (𝓞 L)) (n : ℕ) :
    normalizedLogNorm (I ^ n) = (n : ℝ) * normalizedLogNorm I := by
  unfold normalizedLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]

/-- The common denominator from actualGridLetter, with natural logarithms. -/
theorem actualGridLetter_logNorm {I : Ideal (𝓞 L)} (hI : I ≠ ⊥)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    normalizedLogNorm (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) =
      bits * Real.log 2 + (D + (a : ℝ) * J) * normalizedLogNorm I +
      J * Real.log (b₀ : ℝ) + Real.log (J.factorial : ℝ) := by
  have hi : I ≠ 0 := hI
  have hp : Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} ≠ 0 :=
    natCast_span_ne_bot (by positivity)
  have hq : Ideal.span {(b₀ : 𝓞 L)} ≠ 0 := natCast_span_ne_bot hb
  have hf : factorialIdeal (F := L) J ≠ 0 := natCast_span_ne_bot (Nat.factorial_pos J)
  have hu := mul_ne_zero (pow_ne_zero a hi) hq
  have hv := mul_ne_zero (pow_ne_zero D hi) (pow_ne_zero J hu)
  rw [jetNorm_mul hp (mul_ne_zero hv hf), jetNorm_mul hv hf,
    jetNorm_mul (pow_ne_zero D hi) (pow_ne_zero J hu), jetNorm_pow, jetNorm_pow,
    jetNorm_mul (pow_ne_zero a hi) hq, jetNorm_pow, factorialIdeal,
    normalizedLogNorm_natCast, normalizedLogNorm_natCast, normalizedLogNorm_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

theorem actualGridLetter_logNorm_le {I : Ideal (𝓞 L)} (hI : I ≠ ⊥)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    normalizedLogNorm (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) ≤
      bits * Real.log 2 + (D + (a : ℝ) * J) * normalizedLogNorm I +
      J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ) := by
  rw [actualGridLetter_logNorm hI bits D a b₀ J hb]
  apply add_le_add le_rfl
  rw [← Real.log_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos J))
    (by exact_mod_cast Nat.factorial_le_pow J)

theorem actualGridLetter_ne_bot {I : Ideal (𝓞 L)} (hI : I ≠ ⊥)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J) ≠ ⊥ := by
  have hi : I ≠ 0 := hI
  have hp : Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} ≠ 0 :=
    natCast_span_ne_bot (by positivity)
  have hq : Ideal.span {(b₀ : 𝓞 L)} ≠ 0 := natCast_span_ne_bot hb
  have hf : factorialIdeal (F := L) J ≠ 0 := natCast_span_ne_bot (Nat.factorial_pos J)
  exact mul_ne_zero hp (mul_ne_zero (mul_ne_zero (pow_ne_zero D hi)
    (pow_ne_zero J (mul_ne_zero (pow_ne_zero a hi) hq))) hf)

end Q484.Readout


