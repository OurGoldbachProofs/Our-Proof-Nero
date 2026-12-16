import Q484.Scales.Paper
import Q484.Upper.TargetJetSize
import Q484.PositiveSection.LetterAbsorb

namespace Q484.Stopping
open Filter Q484.Scales Q484.PositiveSection Q484.Upper

theorem target_passive_scale {m D : ℕ → ℕ} (scale : PaperScale m D)
    (k d : ℕ) (B : ℝ) :
    ∀ᶠ i in atTop, let J := m i * ⌈smoothR (m i)⌉₊ ^ (k+65); let N := m i ^ k; let H := smoothR (m i) ^ 2;
      (J:ℝ)+d+1+J ≤ Real.exp H ∧ (d:ℝ)*B+B+1 ≤ Real.exp H ∧
      1+(d:ℝ)*(B*((N:ℝ)+(N:ℝ)*J)) ≤ Real.exp H ∧ (N:ℝ) ≤ Real.exp H := by
  have hm : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [scale.m_top.eventually (targetJetSize k d),
    scale.m_top.eventually letterLogSmooth,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((k+3 : ℕ) : ℝ)),
    hm.eventually (eventually_ge_atTop ((d:ℝ)+3)),
    hm.eventually (eventually_ge_atTop ((d:ℝ)*B+B+1)),
    hm.eventually (eventually_ge_atTop (1+2*(d:ℝ)*|B|))] with i h hl hr hd hb hc
  intro J N H
  have hm1 : 1 ≤ (m i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hj : (J : ℝ) ≤ (m i : ℝ)^2 := by
    exact_mod_cast (show J ≤ m i ^ 2 from h.1)
  have hn : 1 ≤ (N : ℝ) := by
    unfold N
    rw [Nat.cast_pow]
    exact one_le_pow₀ hm1
  have hp : 1 ≤ (m i : ℝ)^2 := one_le_pow₀ hm1
  have hu : (N : ℝ) * (m i : ℝ)^2 * m i ≤ Real.exp H := by
    unfold N H
    rw [Nat.cast_pow, ← pow_add, ← pow_succ, ← Real.log_le_iff_le_exp (by positivity),
      Real.log_pow, sq (smoothR (m i))]
    exact mul_le_mul hr hl (Real.log_nonneg hm1) (smoothR_pos _).le
  have hs : (m i : ℝ)^2 * m i ≤ Real.exp H :=
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hn)
      (Nat.cast_nonneg _)) hu
  refine ⟨?_, hb.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) hp).trans hs), ?_, ?_⟩
  · apply le_trans _ hs
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (m i : ℝ)),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) d)]
  · apply le_trans _ hu
    have h1 := mul_le_mul_of_nonneg_left
      (show (J:ℝ)+1 ≤ 2*(m i:ℝ)^2 by linarith) (Nat.cast_nonneg (α := ℝ) N)
    have h2 := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (N:ℝ)*(m i:ℝ)^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d:ℝ)*|B| by positivity)
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self B)
      (show 0 ≤ (d:ℝ)*((N:ℝ)+(N:ℝ)*J) by positivity)
    linarith only [h2, h3, h4, one_le_mul_of_one_le_of_one_le hn hp]
  · exact le_trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hp).trans
      (le_mul_of_one_le_right (by positivity) hm1)) hu

end Q484.Stopping

