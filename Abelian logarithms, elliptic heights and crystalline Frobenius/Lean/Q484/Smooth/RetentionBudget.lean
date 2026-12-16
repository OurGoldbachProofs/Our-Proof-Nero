import Mathlib

namespace Q484.Smooth

/-- Taking the integer quotient first leaves the same powers of two
below the ratio. Paper lines 519–523. -/
def retentionDepth (N R : ℕ) : ℕ := Nat.log 2 (N / R^20)

theorem retentionPower {N R : ℕ} (hr : 2 ≤ R) (hn : R^20 ≤ N) :
    2^retentionDepth N R * R^20 ≤ N := by
  have hp : 0 < R := by omega
  have h : 0 < N / R^20 := Nat.div_pos hn (by positivity)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < R^20)).mp
  exact Nat.pow_log_le_self 2 h.ne'

/-- The unused remainder is smaller than one cell count. The logarithmic
loss per coordinate is in fact at most the reciprocal of the cell occupancy. -/
theorem retentionLossBound {N D M : ℕ} (hd : 0 < D) (hm : 0 < M)
    (h : D * M ≤ N) :
    Real.log (N : ℝ) - Real.log ((D * (N / D) : ℕ) : ℝ) ≤ 1 / (M : ℝ) := by
  have hq : M ≤ N / D := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  have hp : 0 < N / D := hm.trans_le hq
  have hn : 0 < N := (Nat.mul_pos hd hm).trans_le h
  have hc : 0 < ((D * (N / D) : ℕ) : ℝ) := by positivity
  have hn' : 0 < (N : ℝ) := by positivity
  have hr : (N : ℝ) < ((D * (N / D) : ℕ) : ℝ) + (D : ℝ) := by
    exact_mod_cast (show N < D * (N / D) + D by
      have he := Nat.div_add_mod N D
      have ht := Nat.mod_lt N hd
      omega)
  have hb : (D : ℝ) * (M : ℝ) ≤ ((D * (N / D) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left D hq
  rw [← Real.log_div hn'.ne' hc.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hn' hc)).trans ?_
  rw [div_sub_one hc.ne', div_le_div_iff₀ hc (by positivity : 0 < (M : ℝ)), one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) -
    ((D * (N / D) : ℕ) : ℝ) ≤ (D : ℝ)) (Nat.cast_nonneg M)).trans hb

theorem retentionLoss {N R : ℕ} (hr : 2 ≤ R) (hn : R^20 ≤ N) :
    Real.log (N : ℝ) -
      Real.log ((2^retentionDepth N R * (N / 2^retentionDepth N R) : ℕ) : ℝ)
      ≤ 2 / (R : ℝ)^20 := by
  have hp : 0 < R := by omega
  have h := retentionLossBound (by positivity) (by positivity) (retentionPower hr hn)
  rw [Nat.cast_pow] at h
  exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Q484.Smooth
