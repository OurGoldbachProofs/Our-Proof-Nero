import Q484.Local.BallPlaces

namespace Q484.Local

/-- The common right correction budget in bits. The row bound supplied to
`groupedCorrection` uses natural logarithms, so convert it before rounding. -/
noncomputable def groupRankBits (F : Type*) [Field F] [NumberField F]
    (T : ℕ) (H : ℝ) : ℕ :=
  ⌈(T : ℝ) * (H / Real.log 2) +
    Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1

theorem groupRankBudget (F : Type*) [Field F] [NumberField F]
    (T : ℕ) (H : ℝ) :
    ballThreshold F + T * H ≤ groupRankBits F T H * Real.log 2 := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
  rw [add_div, mul_div_assoc, add_comm]
  unfold ballThreshold groupRankBits Real.logb
  rw [Nat.cast_add, Nat.cast_one]
  exact le_trans (Nat.le_ceil _) (le_add_of_nonneg_right zero_le_one)

theorem groupRankBudget_of_le (F : Type*) [Field F] [NumberField F]
    (T : ℕ) (H : ℝ) (B : ℕ) (h : groupRankBits F T H ≤ B) :
    ballThreshold F + T * H ≤ B * Real.log 2 :=
  (groupRankBudget F T H).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)

end Q484.Local
