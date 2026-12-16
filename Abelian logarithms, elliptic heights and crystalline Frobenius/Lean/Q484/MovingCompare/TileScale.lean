import Q484.Scales.Paper
namespace Q484.MovingCompare
open Q484.Scales Filter Real

theorem eventual_tile_size {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (W b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ w f : ℕ, w ≤ W → 0 < f → f ≤ auxU k (m i) →
      (w:ℝ)*log 2 + log f + log 2 + (b:ℝ)*log (auxU k (m i)) ≤ η/2 * log (D i) := by
  have little := ((U_log k).comp_tendsto scale.m_top).trans scale.log_R
  filter_upwards [((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 2),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (little.const_mul_left ((W:ℝ)+2+b)).bound (show 0 < η/2 by positivity)]
    with i hu hd h
  intro w f hw hf hfu
  have hD : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hU : (2:ℝ) ≤ auxU k (m i) := by exact_mod_cast (show 2 ≤ auxU k (m i) from hu)
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 2) hU
  have hf' := log_le_log (by exact_mod_cast hf : (0:ℝ) < f) (Nat.cast_le.mpr hfu)
  have hw' := mul_le_mul (Nat.cast_le.mpr hw : (w:ℝ) ≤ W) h₂
    (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  change ‖((W:ℝ)+2+b)*log (auxU k (m i))‖ ≤ η/2 * ‖log (D i:ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hD)] at h
  linarith [(le_abs_self _).trans h]

end Q484.MovingCompare
