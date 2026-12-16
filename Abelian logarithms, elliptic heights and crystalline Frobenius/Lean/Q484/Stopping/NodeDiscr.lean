import Q484.Local.BallPlaces

namespace Q484.Stopping
open Q484.Division Q484.Local Real Module

/-- Binary field cost in the node estimate, from the degree and root
discriminant bound in ReceivingSelection. -/
theorem node_discr_log (L : Type*) [Field L] [NumberField L]
    {C : ℝ} {m e : ℕ} (hC : 0 < C) (hm : 0 < m)
    (h : (finrank ℚ L : ℝ) + rootDiscr L ≤ C * (m : ℝ)^e) :
    logb 2 (finrank ℚ L : ℝ) + logb 2 |(NumberField.discr L : ℝ)| /
      (finrank ℚ L : ℝ) ≤ 2 * (log C + e * log m) / log 2 := by
  have hd : 0 < (finrank ℚ L : ℝ) := by
    exact_mod_cast (show 0 < finrank ℚ L from Module.finrank_pos)
  have hr : 0 < rootDiscr L := Real.rpow_pos_of_pos
    (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero L))) _
  rw [← ballThreshold_binary L]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  unfold ballThreshold
  have hp := Real.log_le_log (mul_pos hd hr)
    (mul_le_mul ((le_add_of_nonneg_right hr.le).trans h)
      ((le_add_of_nonneg_left hd.le).trans h) hr.le (by positivity))
  have hcm : 0 < C * (m : ℝ)^e := by positivity
  rw [Real.log_mul hcm.ne' hcm.ne',
    Real.log_mul hC.ne' (by positivity), Real.log_pow] at hp
  linarith

theorem node_discr_budget (L : Type*) [Field L] [NumberField L]
    {C a : ℝ} {m e D : ℕ} (hC : 0 < C) (hm : 0 < m)
    (h : (finrank ℚ L : ℝ) + rootDiscr L ≤ C * (m : ℝ)^e)
    (budget : 2 * (|log C| + e) / log 2 ≤ (D : ℝ) ^ (a / 2)) :
    logb 2 (finrank ℚ L : ℝ) + logb 2 |(NumberField.discr L : ℝ)| /
      (finrank ℚ L : ℝ) ≤ (m : ℝ) * (D : ℝ) ^ (a / 2) := by
  refine (node_discr_log L hC hm h).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg m)))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := (le_abs_self (log C)).trans (le_mul_of_one_le_left (abs_nonneg _) hm1)
  have he := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) by positivity)) (Nat.cast_nonneg e)
  linarith [Nat.cast_nonneg (α := ℝ) e]

end Q484.Stopping
