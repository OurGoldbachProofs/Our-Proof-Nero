import Mathlib

namespace Q484.Height
open PowerSeries

variable {K : Type*} [CommRing K] (σ : PowerSeries K)
    (hσ : ∀ n : ℕ, Even n → coeff n σ = 0)

include hσ

theorem bernardi_rescale_neg (u : K) : rescale (-u) σ = -rescale u σ := by
  ext n
  rw [coeff_rescale, map_neg, coeff_rescale]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hσ n hn, mul_zero, mul_zero, neg_zero]
  · rw [hn.neg_pow, neg_mul]

theorem bernardi_derivative_rescale_neg (u : K) :
    rescale (-u) (derivative σ) = rescale u (derivative σ) := by
  ext n
  rw [coeff_rescale, coeff_rescale]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow]
  · have h : Even (n+1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hn; omega
    rw [coeff_derivative, hσ _ h, zero_mul, mul_zero, mul_zero]

theorem bernardi_second_rescale_neg (u : K) :
    rescale (-u) (derivative (derivative σ)) = -rescale u (derivative (derivative σ)) := by
  apply bernardi_rescale_neg
  intro n hn
  have h : Even (n+1+1) := by rw [Nat.even_iff] at hn ⊢; omega
  rw [coeff_derivative, coeff_derivative, hσ _ h, zero_mul, zero_mul]

theorem bernardi_parity (u : K) :
    rescale (-u) σ = -rescale u σ ∧
    rescale (-u) (derivative σ) = rescale u (derivative σ) ∧
    rescale (-u) (derivative (derivative σ)) = -rescale u (derivative (derivative σ)) :=
  ⟨bernardi_rescale_neg σ hσ u, bernardi_derivative_rescale_neg σ hσ u,
    bernardi_second_rescale_neg σ hσ u⟩

end Q484.Height
