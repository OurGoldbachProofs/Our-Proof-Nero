import Q484.Upper.GridSize
import Q484.Smooth.SliceDimension

namespace Q484.Upper
open Q484.Smooth Q484.Spectral Real

set_option maxRecDepth 4096 in
theorem grid_amplitude {H m N s d U : ℕ}
    (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2))
    (A : Entry (m*s) d → ℂ)
    (he : arrayNorm (A - identityEntry (m*s) d) ≤
      1 / (2 : ℝ)^(U^400) * arrayNorm (identityEntry (m*s) d)) :
    Real.sqrt (Fintype.card (Entry (m*s) d)) ≤ (2 : ℝ)^U ∧
    arrayNorm A ≤ (2 : ℝ)^((U : ℝ)+1) ∧
    arrayNorm (identityEntry (m*s) d) ≤ (2 : ℝ)^((U : ℝ)+1) ∧
    arrayNorm (A - identityEntry (m*s) d) ≤ (2 : ℝ)^((U : ℝ)-(U : ℝ)^400) := by
  have hcard : Fintype.card (Entry (m*s) d) ≤ 2^(2*U) := by
    rw [Fintype.card_congr (gridIndex w e)]
    exact fullSliceHalf hc
  have hs : Real.sqrt (Fintype.card (Entry (m*s) d)) ≤ (2 : ℝ)^U := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, Nat.mul_comm U]
    exact_mod_cast hcard
  have hI : arrayNorm (identityEntry (m*s) d) ≤ (2 : ℝ)^U := by
    refine le_trans ?_ hs
    have h := arrayNorm_of_uniform_error (identityEntry (m*s) d) 0 1 zero_le_one
      (fun j => by simp only [Pi.zero_apply, sub_zero, identityEntry]; split <;> simp)
    simpa using h
  have hε := he.trans (mul_le_mul_of_nonneg_left hI (by positivity))
  have hv : (2 : ℝ)^((U : ℝ)+1) = 2 * (2 : ℝ)^U := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast, mul_comm]
  rw [hv]
  refine ⟨hs, ?_, hI.trans (by linarith [show (0 : ℝ) ≤ 2^U by positivity]), ?_⟩
  · refine (grid_identity_size A he).trans (mul_le_mul ?_ hI (arrayNorm_nonneg _) (by norm_num))
    have hh : 1 / (2 : ℝ)^(U^400) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by norm_num)
    linarith only [hh]
  · rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
      ← Nat.cast_pow, Real.rpow_natCast]
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hε

end Q484.Upper

