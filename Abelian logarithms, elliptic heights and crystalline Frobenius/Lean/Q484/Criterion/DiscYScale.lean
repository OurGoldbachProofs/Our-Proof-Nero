import Q484.Scales.Paper

namespace Q484.Criterion
open Filter Q484.Scales

theorem discYScale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop, let Y := Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊);
      (Y : ℝ) + 2 ≤ smoothR (m i) := by
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)
  filter_upwards [ht.eventually (eventually_ge_atTop ((2 * (k : ℝ) + 2) * Real.log 2)),
    (h.U_R 1 1 (a := 1) zero_lt_one).bound zero_lt_one] with i hi hu
  have hx : 2 * (k : ℝ) + 2 ≤ X (m i) :=
    (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hi
  have hx1 : 1 ≤ X (m i) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx3 : 1 ≤ X (m i)^3 := one_le_pow₀ hx1
  have hr : (auxU 1 (m i) : ℝ) ≤ smoothR (m i) := by
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (smoothR_pos (m i)).le] using hu
  change (Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊) : ℝ) + 2 ≤ smoothR (m i)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  refine le_trans ?_ hr
  refine le_trans ?_ (Nat.le_ceil (X (m i) ^ (10 * 1 : ℕ)))
  refine le_trans ?_ (pow_le_pow_right₀ hx1 (show 4 ≤ 10 * 1 by decide))
  rw [show X (m i)^4 = X (m i)^3 * X (m i) by ring]
  have hc := (Nat.ceil_lt_add_one (zero_le_one.trans hx3)).le
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hx (zero_le_one.trans hx3),
    mul_le_mul_of_nonneg_left hx3 (Nat.cast_nonneg (α := ℝ) k), hx3]

end Q484.Criterion

