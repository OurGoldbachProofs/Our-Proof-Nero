import Q484.Height.BernardiSeriesAdd

namespace Q484.Height
open PowerSeries

variable {K : Type*} [CommRing K] (σ : PowerSeries K)
  (odd : ∀ n : ℕ, Even n → coeff n σ = 0) (norm : coeff 1 σ = 1)

include odd norm

private theorem bernardi_fw_origin :
    rescale (0 : K) σ = 0 ∧ rescale (0 : K) (derivative σ) = 1 := by
  constructor
  · ext n
    cases n with
    | zero => rw [coeff_rescale, odd 0 (by simp), mul_zero, map_zero]
    | succ n => simp
  · ext n
    cases n with
    | zero => rw [coeff_rescale, coeff_derivative, coeff_zero_eq_constantCoeff]; simp [norm]
    | succ n => simp

theorem bernardi_fw_zero_left (v : K) : ReciprocalFactor σ 0 v := by
  obtain ⟨h₀,h₁⟩ := bernardi_fw_origin σ odd norm
  unfold ReciprocalFactor
  rw [zero_add, sub_zero, neg_zero, h₀, h₁, map_zero, map_one]
  ring

theorem bernardi_fw_zero_right (u : K) : ReciprocalFactor σ u 0 := by
  obtain ⟨h₀,h₁⟩ := bernardi_fw_origin σ odd norm
  unfold ReciprocalFactor
  rw [add_zero, zero_sub, h₀, h₁, map_zero, map_one]
  ring

end Q484.Height