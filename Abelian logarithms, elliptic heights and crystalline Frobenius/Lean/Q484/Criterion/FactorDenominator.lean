import Q484.Local.GroupDenominator

namespace Q484.Criterion
open Q484.Local

variable {F L : Type*} [Field F] [NormedField L] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] L] (σ : F →+* L)

include p in
theorem factorDenominator (bits t c : ℕ) :
    ‖σ ((2 : F)^bits)‖⁻¹ ≤ (2 : ℝ)^bits ∧
    ‖σ ((t.factorial : F)^c)‖⁻¹ ≤ (t.factorial : ℝ)^c := by
  constructor
  · simpa only [map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
      padic_integer_inverse_le p (L := L) (show 0 < (2 : ℕ)^bits by positivity)
  · simpa only [map_pow, map_natCast, Nat.cast_pow] using
      padic_integer_inverse_le p (L := L) (pow_pos (Nat.factorial_pos t) c)

include p in
theorem factorDenominatorBound (bits t c degree : ℕ) (Hrecv X B : ℝ)
    (h : max 1 (max ((2 : ℝ)^bits)
      ((2 : ℝ)^(Hrecv / Real.log 2) * (t.factorial : ℝ)^c)) * (max 1 X)^degree ≤
      (2 : ℝ)^B) :
    max 1 (max ‖σ ((2 : F)^bits)‖⁻¹
      ((2 : ℝ)^(Hrecv / Real.log 2) * ‖σ ((t.factorial : F)^c)‖⁻¹)) *
      (max 1 X)^degree ≤ (2 : ℝ)^B := by
  obtain ⟨h₂, hf⟩ := factorDenominator p σ bits t c
  exact le_trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (max_le_max h₂ (mul_le_mul_of_nonneg_left hf (by positivity))))
    (by positivity)) h

end Q484.Criterion
