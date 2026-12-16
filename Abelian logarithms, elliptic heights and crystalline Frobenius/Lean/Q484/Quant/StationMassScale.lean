import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Filter

theorem station_mass_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in atTop, 1 ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ precision a (m i) (D i) ∧
      ∀ (bits : ℕ) (mass : ℝ), (bits : ℝ) ≤ mass →
        2*mass ≤ (m i:ℝ) * smoothR (m i)^c →
        (bits:ℝ) ≤ precision a (m i) (D i) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (h.R_D c (show 0 < 2*a by positivity)).def one_pos] with i hm hd hc
  have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hr : smoothR (m i)^c ≤ (D i : ℝ)^(2*a) := by
    simpa only [Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (smoothR_pos (m i)).le c),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (D i)) (2*a))] using hc
  refine ⟨by exact_mod_cast hm, le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a)), ?_⟩
  intro bits mass hb hmass
  exact hb.trans ((show mass ≤ 2 * mass by linarith [Nat.cast_nonneg (α := ℝ) bits]).trans
    (hmass.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))))

end Q484.Quant
