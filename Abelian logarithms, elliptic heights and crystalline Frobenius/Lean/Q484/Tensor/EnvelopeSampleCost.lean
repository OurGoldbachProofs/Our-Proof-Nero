import Q484.Smooth.GridJointSize
import Q484.Tensor.WaveDen

namespace Q484.Tensor
open NumberField Q484.Smooth

theorem envelopeSampleCost {F : Type} [Field F] [NumberField F]
    (D : Ideal (𝓞 F)) (hD : D ≠ ⊥) (bits n : ℕ) (H : ℝ)
    (h : normalizedLogNorm D ≤ H) :
    Real.logb 2 (Ideal.absNorm
      (((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2 * D) ^ n) : ℝ) /
      (Module.finrank ℚ F : ℝ) ≤ (n : ℝ) * (2 * bits + H / Real.log 2) := by
  let E := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
  have he : E ≠ ⊥ := natCast_span_ne_bot (by positivity : 0 < (2:ℕ)^bits)
  have hE : normalizedLogNorm E = (bits : ℝ) * Real.log 2 := by
    unfold E
    rw [normalizedLogNorm_natCast, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h1 : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hD)
  have h2 : (Ideal.absNorm E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp he)
  have eq : normalizedLogNorm ((E^2 * D)^n) =
      (n : ℝ) * (2 * normalizedLogNorm E + normalizedLogNorm D) := by
    unfold normalizedLogNorm
    simp only [map_pow, map_mul, Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_pow, Real.log_mul (by positivity) h1, Real.log_pow]
    push_cast
    ring
  rw [Real.logb, div_right_comm]
  change normalizedLogNorm ((E^2 * D)^n) / Real.log 2 ≤ _
  rw [eq, hE]
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  apply (div_le_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have hcancel := div_mul_cancel₀ H hlog.ne'
  calc
    _ ≤ (n : ℝ) * (2 * (bits * Real.log 2) + H) := by linarith
    _ = _ := by rw [mul_assoc, add_mul, hcancel]; ring

end Q484.Tensor

