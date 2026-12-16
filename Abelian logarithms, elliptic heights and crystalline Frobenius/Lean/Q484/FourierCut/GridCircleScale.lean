import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

theorem grid_circle_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {d : ℕ} (v : Fin d → Fin d → ℂ) :
    ∀ᶠ j in atTop, ∀ b a : ℕ, b + 2 ≤ a →
      let R := smoothR (m j)
      ∀ r : ℝ, 0 < r → r ≤ 1 / R^a →
        r < 2 * r ∧ (2 * r) * (∑ i, ‖v i‖) ≤ (R ^ ((b : ℝ) + 1))⁻¹ := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (2 * ∑ i, ‖v i‖))]
    with j hR hv
  intro b a ha R r hr hu
  have hR' : 1 ≤ R := hR
  have hp : 0 < R := smoothR_pos _
  refine ⟨by linarith,?_⟩
  rw [Real.rpow_add_one hp.ne', Real.rpow_natCast]
  calc
    _ = r * (2 * ∑ i, ‖v i‖) := by ring
    _ ≤ (1 / R^(b+2)) * R := mul_le_mul
      (hu.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR' ha)))
      hv (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end Q484.FourierCut
