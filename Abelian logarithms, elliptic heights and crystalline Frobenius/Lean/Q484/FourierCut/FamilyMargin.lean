import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

theorem family_margin {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (_hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop, 0 < m j ^ k ∧
      0 < 8 * (smoothR (m j)^b)⁻¹ ∧ 8 * (smoothR (m j)^b)⁻¹ ≤ 1 := by
  have ht : Tendsto (fun j => smoothR (m j)) atTop atTop := smooth_top.comp h.m_top
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
  filter_upwards [ht.eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_gt_atTop 0)] with j hr hm
  change 8 ≤ smoothR (m j) at hr
  have hp := smoothR_pos (m j)
  refine ⟨pow_pos hm _, by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact hr.trans (by simpa using
    (pow_le_pow_right₀ (by linarith : 1 ≤ smoothR (m j)) hb))

end Q484.FourierCut
