import Q484.MovingCompare.OrbitScaleLoss

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem orbit_zero_precision_fails {m D : ℕ → ℕ} (scale : PaperScale m D) (k C : ℕ) :
    ∀ᶠ i in atTop,
      let W := (m i:ℝ) * smoothR (m i)^((C+130:ℕ):ℝ)
      precision 0 (m i) (D i) < 200*(auxU k (m i):ℝ)*(W*smoothR (m i)) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (U_pos k),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hm hu hr
  intro W
  have hR : 1 ≤ smoothR (m i) := hr
  have hU : (1:ℝ) ≤ auxU k (m i) := by exact_mod_cast Nat.succ_le_of_lt hu
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hw : (m i:ℝ) ≤ W :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR (by positivity))
  have hw' : (m i:ℝ) ≤ W*smoothR (m i) :=
    hw.trans (le_mul_of_one_le_right (zero_le_one.trans (hm'.trans hw)) hR)
  simp only [precision,mul_zero,Real.rpow_zero,mul_one]
  linarith only [hm',hw',mul_le_mul_of_nonneg_right hU (zero_le_one.trans (hm'.trans hw'))]

end Q484.MovingCompare
