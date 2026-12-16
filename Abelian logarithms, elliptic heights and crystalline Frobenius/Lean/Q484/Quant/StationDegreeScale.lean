import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Filter

theorem station_degree_scale {m D : ℕ → ℕ} (h : PaperScale m D) (c : ℝ) :
    ∀ᶠ i in atTop, 2 ≤ smoothR (m i) ∧
      ∀ b d : ℕ, ((b+2 : ℕ):ℝ) ≤ smoothR (m i) →
      (d:ℝ) ≤ m i * smoothR (m i)^c →
      ((b+2)*d : ℕ) ≤ m i ^ 2 ∧
      (((b+2)*d : ℕ):ℝ) ≤ m i * smoothR (m i)^(c+2) := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (h.R_D (c+2) zero_lt_one).def one_pos,
    (h.D_m 1 zero_lt_one).def one_pos] with i hR hD hm
  change 2 ≤ smoothR (m i) at hR
  have h1 : smoothR (m i)^(c+2) ≤ (D i:ℝ) := by
    simpa only [Real.norm_eq_abs, one_mul, Real.rpow_one,
      abs_of_nonneg (Real.rpow_nonneg (smoothR_pos (m i)).le (c+2)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hD
  have h2 : (D i:ℝ) ≤ m i := by
    simpa only [Real.norm_eq_abs, one_mul, Real.rpow_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hm
  refine ⟨hR, fun b d hb hd => ?_⟩
  have hr := smoothR_pos (m i)
  have ht : (((b+2)*d : ℕ):ℝ) ≤ m i * smoothR (m i)^(c+2) := by
    rw [Nat.cast_mul, Real.rpow_add hr, Real.rpow_two]
    have hb' := hb.trans (le_self_pow₀ (by linarith only [hR] : 1 ≤ smoothR (m i)) (by decide : (2:ℕ) ≠ 0))
    exact (mul_le_mul hb' hd (Nat.cast_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
  refine ⟨?_, ht⟩
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _))
  rw [← pow_two] at ht'
  exact_mod_cast ht'

end Q484.Quant
