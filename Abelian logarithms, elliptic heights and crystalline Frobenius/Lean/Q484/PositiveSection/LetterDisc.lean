import Q484.Local.BallPlaces

namespace Q484.PositiveSection
open Q484.Division Q484.Local Module Filter

theorem letterDisc (C : ℝ) (e : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type*) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + rootDiscr F ≤ C * (m : ℝ)^e →
      ballThreshold F ≤ (m : ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    ((Real.tendsto_exp_div_pow_atTop (e + e)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (C * C))] with m hm he
  intro F _ _ h
  change C * C ≤ Real.exp (m : ℝ) / (m : ℝ)^(e + e) at he
  rw [le_div_iff₀ (by positivity), pow_add, mul_mul_mul_comm] at he
  have hd : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hr : 0 < rootDiscr F := Real.rpow_pos_of_pos
    (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))) _
  have hl := (le_add_of_nonneg_right hr.le).trans h
  have hu := (le_add_of_nonneg_left hd.le).trans h
  exact (Real.log_le_iff_le_exp (mul_pos hd hr)).mpr
    ((mul_le_mul hl hu hr.le (hd.le.trans hl)).trans he)

theorem letterDiscOfLevel {m N : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (C : ℝ) (hC : 0 ≤ C) (e k : ℕ) (hn : ∀ᶠ i in atTop, N i ≤ m i ^ k) :
    ∀ᶠ i in atTop, ∀ (F : Type*) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + rootDiscr F ≤ C * (N i : ℝ)^e →
      ballThreshold F ≤ (m i : ℝ) := by
  filter_upwards [hm.eventually (letterDisc C (k * e)), hn] with i hi hN
  intro F _ _ h
  apply hi F
  refine h.trans ?_
  rw [pow_mul]
  have hcast : (N i : ℝ) ≤ (m i : ℝ)^k := by exact_mod_cast hN
  gcongr

end Q484.PositiveSection
