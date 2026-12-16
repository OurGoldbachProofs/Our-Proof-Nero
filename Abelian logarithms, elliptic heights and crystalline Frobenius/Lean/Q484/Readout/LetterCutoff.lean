import Q484.Scales.Paper

namespace Q484.Readout
open Filter Q484.Scales

theorem letterCutoff {m D : ℕ → ℕ} (h : PaperScale m D) (b : ℕ)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Tendsto (fun i => (⌈precision a (m i) (D i) * smoothR (m i)^s⌉₊ : ℝ) *
      (smoothR (m i)^b)⁻¹) atTop atTop := by
  have ht : Tendsto (fun i => smoothR (m i)) atTop atTop := smooth_top.comp h.m_top
  have hpow : ∀ᶠ i in atTop, smoothR (m i)^(b+1) ≤ (m i : ℝ) := by
    filter_upwards [((h.R_D ((b+1 : ℕ) : ℝ) zero_lt_one).trans
      (h.D_m 1 zero_lt_one)).def zero_lt_one] with i hi
    have hr := smoothR_pos (m i)
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ smoothR (m i)^(b+1)),
      Nat.abs_cast, one_mul] using hi
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [hpow, ht.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hi hr hd
  have hp := smoothR_pos (m i)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_succ']
  refine hi.trans (le_trans ?_ (Nat.le_ceil _))
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd : (1:ℝ) ≤ D i) (by positivity : 0 ≤ 2*a))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hs))

end Q484.Readout
