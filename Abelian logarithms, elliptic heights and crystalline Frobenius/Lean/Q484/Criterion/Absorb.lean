import Mathlib

namespace Q484.Criterion

/-- A polynomial loss in the correction to the kernel can be absorbed
uniformly for m in the sampling interval (bounded-degree measure proof). -/
theorem absorb_polynomial_loss (M : ℝ) (N m : ℕ)
    (hM : 16 + 2 * (N : ℝ) ≤ M) (hm : 1 ≤ m) (hu : (m : ℝ) ≤ 2 * M) :
    (m : ℝ) ^ N * (2 : ℝ) ^ (-(M ^ 5)) ≤ (2 : ℝ) ^ (-((m : ℝ) ^ 4)) := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlarge : 1 ≤ M := by linarith
  have hpos : 0 ≤ M := by linarith
  have hfour : M ≤ M ^ 4 := by
    calc
      M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 4 := pow_le_pow_right₀ hlarge (by decide)
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpower : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : ∀ j : ℕ, (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [hnat m]
  have hpoly : (m : ℝ) ^ N ≤ (2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hpower N
  have hsum : (m : ℝ) * N + (m : ℝ) ^ 4 ≤ M ^ 5 := by
    calc
      _ ≤ (2 * M ^ 4) * N + (2 * M) ^ 4 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by linarith) hn
        · exact pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le m)) hu 4
      _ = (16 + 2 * (N : ℝ)) * M ^ 4 := by ring
      _ ≤ M * M ^ 4 := mul_le_mul_of_nonneg_right hM (pow_nonneg hpos 4)
      _ = M ^ 5 := by ring
  calc
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) * (2 : ℝ) ^ (-(M ^ 5)) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Criterion
