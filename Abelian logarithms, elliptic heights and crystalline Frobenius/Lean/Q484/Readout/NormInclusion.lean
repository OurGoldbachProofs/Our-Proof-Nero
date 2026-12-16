import Mathlib

namespace Q484.Readout

open NumberField FractionalIdeal

theorem fractional_absNorm_antitone {F : Type*} [Field F] [NumberField F]
    {I J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F}
    (hI : I ≠ 0) (hIJ : I ≤ J) : absNorm J ≤ absNorm I := by
  have hJ : J ≠ 0 := fun hj => hI (le_antisymm (hIJ.trans_eq hj) (zero_le _))
  have hle : I * J⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hIJ (zero_le J⁻¹)).trans_eq (mul_inv_cancel₀ hJ)
  obtain ⟨A, hA⟩ := le_one_iff_exists_coeIdeal.mp hle
  have he : (Ideal.absNorm A : ℚ) * absNorm J = absNorm I := by
    rw [← coeIdeal_absNorm (K := F), hA, ← map_mul, mul_assoc, inv_mul_cancel₀ hJ, mul_one]
  have hn : Ideal.absNorm A ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_mul] at he
    exact hI (absNorm_eq_zero_iff.mp he.symm)
  rw [← he]
  exact le_mul_of_one_le_left (absNorm_nonneg J)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

end Q484.Readout
