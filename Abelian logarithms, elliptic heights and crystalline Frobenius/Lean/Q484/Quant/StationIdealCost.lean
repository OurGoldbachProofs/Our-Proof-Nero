import Q484.Readout.DiscCover

namespace Q484.Quant
open NumberField Q484.Readout
open scoped NumberField

/-- Normalized covering cost of the common ideal clearing the endpoint. -/
theorem stationIdealCost {F : Type} [Field F] [NumberField F]
    (bits rows window : ℕ) (E : Ideal (𝓞 F)) (hE : E ≠ ⊥) :
    let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
    discCost (((D^2 * E)^(rows*window+2) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      ((rows*window+2 : ℕ) : ℝ) * (2 * bits +
        Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) := by
  intro D
  have hp : (Ideal.absNorm E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hE)
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hn : (Ideal.absNorm D : ℝ) = ((2 : ℝ)^bits)^(Module.finrank ℚ F) := by
    unfold D
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
    norm_cast
  rw [discCost, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    map_pow, map_mul, map_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, hn,
    Real.logb_pow, Real.logb_mul (by positivity) hp, Real.logb_pow,
    Real.logb_pow, Real.logb_pow]
  have htwo : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [htwo]
  push_cast
  field_simp
  <;> ring

end Q484.Quant
