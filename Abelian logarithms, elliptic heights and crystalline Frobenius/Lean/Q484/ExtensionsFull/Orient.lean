import Q484.ExtensionsFull.Node

namespace Q484.ExtensionsFull
open Q484.Criterion
variable {F I J : Type*} [Field F] [Algebra ℚ F]

noncomputable def orient (imag : F) (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ)
    (σ : F →ₐ[ℚ] ℂ) : Matrix I J ℂ :=
  if 0 < (σ imag).im then Z σ else (Z (conjEmbedding σ)).map (starRingEnd ℂ)

theorem orient_cases (imag : F) (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) :
    orient imag Z σ = Z σ ∨ orient imag Z σ = (Z (conjEmbedding σ)).map (starRingEnd ℂ) := by
  unfold orient
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem orient_conj (imag : F) (himag : imag ^ 2 = -1)
    (Z : (F →ₐ[ℚ] ℂ) → Matrix I J ℂ) (σ : F →ₐ[ℚ] ℂ) (i : I) (j : J) :
    orient imag Z (conjEmbedding σ) i j = star (orient imag Z σ i j) := by
  have hn : (σ imag).im ≠ 0 := by
    intro hz
    have hs : σ imag ^ 2 = -1 := by rw [← map_pow, himag, map_neg, map_one]
    have hr := congrArg Complex.re hs
    simp [pow_two, Complex.mul_re, hz] at hr
    nlinarith [sq_nonneg (σ imag).re]
  have hc : (conjEmbedding σ imag).im = -(σ imag).im := rfl
  unfold orient
  rw [hc, conjEmbedding_twice]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [if_pos (neg_pos.mpr h), if_neg (not_lt.mpr h.le)]
    exact (star_star _).symm
  · rw [if_neg (not_lt.mpr (neg_nonpos.mpr h.le)), if_pos h]
    rfl

end Q484.ExtensionsFull
