import Q484.Smooth.GridDen
import Q484.Smooth.IdealNorm

namespace Q484.Smooth
open scoped NumberField

theorem grid_den_norm {K : Type*} [Field K] [NumberField K]
    (D E : Ideal (𝓞 K)) (n : ℕ) (hd : D ≠ ⊥) (he : E ≠ ⊥) :
    normalizedLogNorm (D * ((D^2 * E)^n * D)) =
      2 * normalizedLogNorm D + n * (2 * normalizedLogNorm D + normalizedLogNorm E) := by
  have hD : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd)
  have hE : (Ideal.absNorm E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp he)
  unfold normalizedLogNorm
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul hD (by positivity), Real.log_mul (by positivity) hD,
    Real.log_pow, Real.log_mul (by positivity) hE, Real.log_pow]
  push_cast
  ring

end Q484.Smooth
