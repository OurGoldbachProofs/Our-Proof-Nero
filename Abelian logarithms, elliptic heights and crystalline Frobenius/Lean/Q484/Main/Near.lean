import Q484.Main.Assemble
import Q484.Main.Scale

namespace Q484.Main

theorem near_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) (x : E) {n m d : ℕ}
    (hn : 32 ≤ n) (hnm : n ≤ m) (hm : m ≤ 2*n) (hd : d ≤ n)
    (h : Metric.infDist x (W : Set E) ≤ ((2:ℝ)^(n^5))⁻¹) :
    ∃ v ∈ W, ((m:ℝ)^d)^3 * ‖x-v‖ < 1 ∧
      6 * ((m:ℝ)^d)^6 * ‖x-v‖ ≤ ((2:ℝ)^(m^4))⁻¹ := by
  letI := FiniteDimensional.proper ℂ E
  obtain ⟨v, hv, heq⟩ := W.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, W.zero_mem⟩ x
  rw [heq, dist_eq_norm] at h
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact ⟨v, hv, level_accuracy hn hnm hm hd (one_le_pow₀ h1) le_rfl (norm_nonneg _) h⟩

open Filter
theorem eventually_anchor_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : E →L[ℂ] ℂ) (z : E) (hne : Φ z ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → ‖Φ‖ ≤ (m:ℝ)^d ∧
      ‖z‖ ≤ (m:ℝ)^d ∧ 1 ≤ ‖Φ z‖ / 2 * (m:ℝ)^d := by
  have hp : 0 < ‖Φ z‖ / 2 := half_pos (norm_pos_iff.mpr hne)
  have hg := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hg.eventually (eventually_ge_atTop ‖Φ‖),
    hg.eventually (eventually_ge_atTop ‖z‖),
    hg.eventually (eventually_ge_atTop (1 / (‖Φ z‖ / 2))),
    hg.eventually (eventually_ge_atTop 1)] with m hf hz hi h1
  intro d hd
  have hb : (m:ℝ) ≤ (m:ℝ)^d := by
    simpa using (pow_le_pow_right₀ h1 hd)
  refine ⟨le_trans hf hb, le_trans hz hb, ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp (le_trans hi hb)

end Q484.Main
