import Q484.Scales.Paper

namespace Q484.Stopping
open Filter Q484.Scales

theorem target_decay_scale {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a : ℝ} (ha : 0 ≤ a) (T C : ℝ) {d₀ : ℕ} (hT : 0 < a ∨ T ≤ d₀) :
    ∀ᶠ i in atTop, let R := smoothR (m i); let P := precision a (m i) (D i);
      1 ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ P ∧ 32 ≤ R ∧
      2 * ((m i : ℝ) * C) + 2 ≤ P * R ∧ (m i : ℝ) * R ^ T ≤ P * R ^ d₀ := by
  have htop := smooth_top.comp scale.m_top
  have hpow : ∀ᶠ i in atTop, smoothR (m i) ^ T ≤
      (D i : ℝ) ^ (2*a) * smoothR (m i) ^ d₀ := by
    rcases hT with hpos | hle
    · filter_upwards [htop.eventually (eventually_ge_atTop 1),
        (scale.R_D T (show 0 < 2*a by positivity)).def zero_lt_one] with i hr ht
      have hR := smoothR_pos (m i)
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le T),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (D i)) (2*a)),
        one_mul] at ht
      exact ht.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
    · filter_upwards [htop.eventually (eventually_ge_atTop 1),
        scale.D_top.eventually (eventually_ge_atTop 1)] with i hr hd
      have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
      have hle' : smoothR (m i) ^ T ≤ smoothR (m i) ^ (d₀ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr hle
      rw [Real.rpow_natCast] at hle'
      have hR := smoothR_pos (m i)
      exact hle'.trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow hd' (by positivity)))
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    htop.eventually (eventually_ge_atTop 32),
    htop.eventually (eventually_ge_atTop (2*C+2)),
    hpow]
    with i hm hd hr hc ht
  have hm' : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  have hd' : 1 ≤ (D i : ℝ) := by exact_mod_cast hd
  have hp : (m i : ℝ) ≤ precision a (m i) (D i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd' (by positivity))
  refine ⟨hm', hp, hr, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (m i))
    change (m i : ℝ) * (2*C+2) ≤ (m i : ℝ) * smoothR (m i) at h
    exact le_trans (by linarith : 2 * ((m i : ℝ) * C) + 2 ≤ (m i : ℝ) * smoothR (m i))
      (mul_le_mul_of_nonneg_right hp (smoothR_pos _).le)
  · unfold precision
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end Q484.Stopping
