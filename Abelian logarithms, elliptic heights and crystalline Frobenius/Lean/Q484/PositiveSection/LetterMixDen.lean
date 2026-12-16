import Q484.Smooth.IdealNorm

namespace Q484.PositiveSection
open Q484.Smooth
open scoped NumberField

variable {X K : Type*} [Field K] [NumberField K]
    {D E : Ideal (𝓞 K)} {A B : Matrix X X K}

theorem letterMixDen [Fintype X]
    (ha : ∀ i j, IdealClears D (A i j)) (hb : ∀ i j, IdealClears E (B i j))
    (i j : X) : IdealClears (D * E) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact IdealClears.sum fun k _ => (ha i k).mul (hb k j)

theorem letterMixDenRight (D : Ideal (𝓞 K))
    (hb : ∀ i j, IdealClears E (B i j)) (i j : X) :
    IdealClears (D * E) (B i j) :=
  (hb i j).restrict (by rw [mul_comm]; exact Ideal.mul_le_left)

theorem letterMixDenNorm (hd : D ≠ ⊥) (he : E ≠ ⊥) :
    normalizedLogNorm (D * E) = normalizedLogNorm D + normalizedLogNorm E := by
  have hD : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd)
  have hE : (Ideal.absNorm E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp he)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul hD hE, add_div]

end Q484.PositiveSection
