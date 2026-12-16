import Q484.Scales.Absorption

namespace Q484.Stopping
open Q484.Scales Filter

theorem target_edge_scale19 {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) : ∀ᶠ i in atTop,
    (2 * ⌈smoothR (m i)⌉₊^19) * (k * m i) ≤ m i ^ k := by
  filter_upwards [scale.absorb k (2^20*k) 0 19 (show (0:ℝ)<1 by norm_num),
    (scale.D_m 1 (show (0:ℝ)<1 by norm_num)).def zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i ha hd hr hm
  let x := smoothR (m i)
  have hx : 1 ≤ x := hr
  have hc : (⌈x⌉₊:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hdm : (D i:ℝ) ≤ m i := by simpa using hd
  have hsmall : (2:ℝ)^20*k*x^19 ≤ (D i:ℝ) := by
    rw [Real.rpow_zero,mul_one,Real.rpow_one,show (19:ℝ) = (↑(19:ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at ha
    exact ha
  have hle : (2 * ⌈x⌉₊^19) * k ≤ m i := by
    have hreal : (2:ℝ) * (⌈x⌉₊:ℝ)^19 * k ≤ m i := calc
      _ ≤ 2 * (2*x)^19 * k := by gcongr
      _ = 2^20*k*x^19 := by ring
      _ ≤ _ := hsmall.trans hdm
    exact_mod_cast hreal
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right (m i) hle).trans
    ((pow_two (m i)).symm.le.trans (Nat.pow_le_pow_right hm hk))

end Q484.Stopping
