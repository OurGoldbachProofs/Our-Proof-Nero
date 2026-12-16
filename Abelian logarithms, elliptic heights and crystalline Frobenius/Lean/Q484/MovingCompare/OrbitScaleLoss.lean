import Q484.Scales.Absorption

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem orbit_scale_loss {m D : ℕ → ℕ} (scale : PaperScale m D) (k C : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      200 * (auxU k (m i) : ℝ) * ((m i : ℝ) * smoothR (m i) ^ ((C + 130 : ℕ) : ℝ))
        ≤ precision a (m i) (D i) ∧
      1 ≤ (m i : ℝ) * smoothR (m i) ^ ((C + 130 : ℕ) : ℝ) ∧
      1 ≤ (auxU k (m i) : ℝ) ∧
      2 * precision a (m i) (D i) ≤ precision a (m i) (D i) * smoothR (m i) := by
  filter_upwards [scale.absorb k 200 1 ((C + 130 : ℕ) : ℝ) (show 0 < 2*a by positivity),
    scale.m_top.eventually (eventually_ge_atTop 1), scale.m_top.eventually (U_pos k),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i h hm hu hr
  have hR : 2 ≤ smoothR (m i) := hr
  have hM : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hU : (1 : ℝ) ≤ auxU k (m i) := by exact_mod_cast Nat.succ_le_of_lt hu
  refine ⟨?_, one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (le_trans (by norm_num) hR) (by positivity)), hU, ?_⟩
  · rw [Real.rpow_one] at h
    rw [mul_left_comm, precision]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hR (by unfold precision; positivity)

end Q484.MovingCompare
