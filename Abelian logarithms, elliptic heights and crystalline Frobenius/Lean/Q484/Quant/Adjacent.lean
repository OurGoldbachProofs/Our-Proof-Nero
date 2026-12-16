import Q484.Quant.PowerLevel
namespace Q484.Quant

theorem adjacent_level (C Y : ℝ) (j : ℕ) :
    powerLevel C Y (j+1) ^ 100 = powerLevel C Y j := by
  unfold powerLevel
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ) ^ (C * Y))]
  congr 1
  rw [pow_succ]
  norm_num
  field_simp

theorem adjacent_bounds {C Y : ℝ} (hc : 0 < C) (hy : 0 ≤ Y) (j : ℕ)
    (h : 2 ≤ powerLevel C Y (j+1)) :
    (naturalLevel C Y (j+1) : ℝ)^14 ≤ powerLevel C Y j ∧
      powerLevel C Y j ≤ (naturalLevel C Y (j+1) : ℝ)^100 := by
  obtain ⟨hl,hu⟩ := naturalLevel_bounds hc hy (j+1)
  rw [← adjacent_level C Y j]
  refine ⟨?_,pow_le_pow_left₀ (by linarith) hl _⟩
  have hh := hu.trans (mul_le_mul_of_nonneg_right h (by linarith))
  rw [← sq] at hh
  refine (pow_le_pow_left₀ (by positivity) hh 14).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

theorem adjacent_cost {C Y : ℝ} (j L b f : ℕ) (hL : 2 ≤ L) (hb : 1 ≤ b) (hf : f ≤ b)
    (h : (L:ℝ)^(2*b) ≤ powerLevel C Y (j+1)^((1:ℝ)/20)) :
    (2*L)^f ≤ naturalLevel C Y (j+1) ∧ L ≤ naturalLevel C Y (j+1) ∧
      (L:ℝ)^(2*b) ≤ powerLevel C Y j ^ ((1:ℝ)/20) := by
  have hp : 0 < powerLevel C Y (j+1) := by unfold powerLevel; positivity
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hu := (one_le_pow₀ (n:=2*b) hl).trans h
  have hone : 1 ≤ powerLevel C Y (j+1) := by
    by_contra! ha
    have hlt := Real.rpow_lt_rpow hp.le ha (by norm_num : (0:ℝ) < 1/20)
    rw [Real.one_rpow] at hlt
    exact hu.not_gt hlt
  have hh : L^(2*b) ≤ naturalLevel C Y (j+1) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    have ht := Real.rpow_le_rpow_of_exponent_le hone (by norm_num : (1:ℝ)/20 ≤ 1)
    rw [Real.rpow_one] at ht
    exact h.trans (ht.trans (Nat.le_ceil _))
  refine ⟨?_,(Nat.le_self_pow (by omega : 2*b ≠ 0) L).trans hh,?_⟩
  · refine (Nat.pow_le_pow_left (show 2*L ≤ L^2 by nlinarith) f).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hh
  · rw [← adjacent_level C Y j]
    exact h.trans (Real.rpow_le_rpow hp.le
      (by simpa using pow_le_pow_right₀ hone (show 1 ≤ 100 by decide)) (by norm_num))

end Q484.Quant

