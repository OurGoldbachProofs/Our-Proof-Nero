import Mathlib

namespace Q484.Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bounds for an approximant to the fixed anchor in the proof following (polyH). -/
theorem anchorBounds (Φ : E →L[ℂ] ℂ) {a v : E}
    (h : ‖Φ‖ * ‖a - v‖ < ‖Φ a‖ / 2) :
    Φ v ≠ 0 ∧ ‖Φ a‖ / 2 ≤ ‖Φ v‖ ∧ ‖v‖ ≤ ‖a‖ + ‖a - v‖ := by
  have he := Φ.le_opNorm (a - v)
  rw [map_sub] at he
  have ht := norm_sub_norm_le (Φ a) (Φ v)
  have hp : 0 < ‖Φ v‖ := by linarith [norm_nonneg (Φ a)]
  refine ⟨norm_pos_iff.mp hp, by linarith, ?_⟩
  have hb := norm_sub_norm_le v a
  rw [norm_sub_rev v a] at hb
  linarith

/-- Correct an approximant inside the subspace to cancel the functional exactly.
This is the analytic correction after (polyH), before the stopping estimate. -/
theorem kernelApprox (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) {x y v : E}
    (hx : Φ x = 0) (hy : y ∈ W) (hv : v ∈ W) (hne : Φ v ≠ 0) :
    ∃ z ∈ W, Φ z = 0 ∧ ‖x - z‖ ≤ (1 + ‖Φ‖ / ‖Φ v‖ * ‖v‖) * ‖x - y‖ := by
  refine ⟨y - (Φ y / Φ v) • v, W.sub_mem hy (W.smul_mem _ hv), ?_, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
  · have he := Φ.le_opNorm (x - y)
    rw [map_sub, hx, zero_sub, norm_neg] at he
    rw [show x - (y - (Φ y / Φ v) • v) = x - y + (Φ y / Φ v) • v by abel]
    calc
      _ ≤ ‖x - y‖ + ‖(Φ y / Φ v) • v‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖Φ y‖ / ‖Φ v‖ * ‖v‖ := by rw [norm_smul, norm_div]
      _ ≤ ‖x - y‖ + (‖Φ‖ * ‖x - y‖) / ‖Φ v‖ * ‖v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))
      _ = _ := by ring

end Q484.Criterion
