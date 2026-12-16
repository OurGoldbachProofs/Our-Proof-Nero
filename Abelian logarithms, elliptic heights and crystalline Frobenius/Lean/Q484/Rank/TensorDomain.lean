import Q484.Rank.DivisionAlgebra

namespace Q484.Rank

/-- Clearing the two denominators reduces a zero product in the rational
endomorphism algebra to a torsion product in the integral ring. -/
theorem rationalTensor_noZeroDivisors {S : Type*} [Ring S] [CharZero S]
    (h : ∀ s t : S, s ≠ 0 → s * t = 0 → t = 0) :
    NoZeroDivisors (TensorProduct ℤ ℚ S) := by
  constructor
  intro x y hxy
  obtain ⟨a, ha, s, hs⟩ := rationalTensor_denominator x
  obtain ⟨b, hb, t, ht⟩ := rationalTensor_denominator y
  have hz : rationalTensor S (s * t) = 0 := by
    rw [rationalTensor_mul, ← hs, ← ht, smul_mul_assoc, mul_smul_comm, hxy,
      smul_zero, smul_zero]
  obtain ⟨n, hn, hnz⟩ := (rationalTensor_eq_zero_iff (s * t)).mp hz
  rw [zsmul_eq_mul] at hnz
  have hst := h (n : S) (s * t) (by exact_mod_cast hn) hnz
  by_cases hs0 : s = 0
  · left
    rw [hs0, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by exact_mod_cast ha)
  · right
    rw [h s t hs0 hst, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at ht
    exact (smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hb)

end Q484.Rank
