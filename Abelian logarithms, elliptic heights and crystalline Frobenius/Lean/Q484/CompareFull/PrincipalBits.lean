import Q484.Smooth.IdealNorm

namespace Q484.CompareFull
open Q484.Smooth
open scoped NumberField

theorem principalBits {F : Type} [Field F] [NumberField F] {G : Ideal (𝓞 F)}
    {U bits : ℕ} {a : ℝ} (hU : 1 ≤ U)
    (hheight : normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ) ≤ a) :
    (bits:ℝ) ≤ a := by
  have hlog : 0 ≤ Real.log (Ideal.absNorm G : ℝ) := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm G) with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm G from h))
  have hpos : 0 ≤ normalizedLogNorm G / Real.log 2 :=
    div_nonneg (div_nonneg hlog (Nat.cast_nonneg _)) (Real.log_pos (by norm_num)).le
  refine le_trans ?_ ((le_add_of_nonneg_left hpos).trans hheight)
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right bits (by omega))

theorem principalBitsScale (m : ℕ) (z : ℝ) {D α R : ℝ}
    (hD : 1 ≤ D) (hα : 0 ≤ α) (hR : 1 ≤ R) :
    (m:ℝ)*R^z ≤ ((m:ℝ)*D^(2*α))*R^z ∧ (m:ℝ)*R^z ≤ (m:ℝ)*R^(z+1) := by
  constructor
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hD (by positivity))) (Real.rpow_nonneg (zero_le_one.trans hR) _)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)

end Q484.CompareFull
