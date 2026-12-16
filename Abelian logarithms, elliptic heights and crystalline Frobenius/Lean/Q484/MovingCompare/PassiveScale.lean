import Q484.Scales.Paper
namespace Q484.MovingCompare
open Q484.Scales Filter Real
set_option maxHeartbeats 1000000

theorem eventual_passive {m D : ℕ → ℕ} (scale : PaperScale m D) (k W : ℕ)
    {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ w f d H : ℕ, w ≤ W → 0 < f →
      log d + log H ≤ C * f * log (smoothR (m i)) →
      log d + log H + 1 + 7*log 2 + 600*log (auxU k (m i)) ≤
        (f:ℝ)*(η/2 * log (D i) - w) := by
  have top := Real.tendsto_log_atTop.comp (smooth_top.comp scale.m_top)
  filter_upwards [top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    ((U_log k).comp_tendsto scale.m_top).bound zero_lt_one,
    (scale.log_R.const_mul_left (C + W + 608)).bound (show 0 < η/2 by positivity)]
    with i hR hD hU h
  have hD' : (1:ℝ) ≤ D i := by exact_mod_cast hD
  change 1 ≤ log (smoothR (m i)) at hR
  change ‖log (auxU k (m i))‖ ≤ 1 * ‖log (smoothR (m i))‖ at hU
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hR),one_mul] at hU
  change ‖(C+W+608)*log (smoothR (m i))‖ ≤ η/2 * ‖log (D i:ℝ)‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hD')] at h
  intro w f d H hw hf hd
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hw' : (w:ℝ) ≤ W := by exact_mod_cast hw
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hwr := hw'.trans (le_mul_of_one_le_right (Nat.cast_nonneg W) hR)
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Nat.cast_nonneg (α := ℝ) f)
  have h₂' := mul_le_mul_of_nonneg_left hwr (Nat.cast_nonneg (α := ℝ) f)
  have h₃ := le_mul_of_one_le_left (zero_le_one.trans hR) hf'
  linarith [(le_abs_self _).trans hU]

end Q484.MovingCompare
