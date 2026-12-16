import Q484.MovingCompare.CostProfile

namespace Q484.Quant
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Filter Real Q484.Scales Q484.MovingCompare

theorem word_small_of_eight {u : ℕ} (hu : 8 ≤ u) :
    let U := (u : ℝ)
    let tol := (2 : ℝ)^(-(U^350))
    let Dhalf := 4 * U^102
    0 < Dhalf ∧ 0 ≤ tol ∧ ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1 ∧
      tol < 1 ∧ (3 / log 2) * tol + Dhalf⁻¹ < 1 := by
  intro U tol Dhalf
  have hU : 0 < U := Nat.cast_pos.mpr (by omega)
  obtain ⟨ht,hs,hf⟩ := upper_tolerance hu (le_refl Dhalf) (le_refl (U^102))
  exact ⟨by unfold Dhalf; positivity, by unfold tol; positivity, hf, ht, hs⟩

theorem word_small {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let q := upperQ α (m i) (D i)
      let tol := (2 : ℝ)^(-(U^350))
      let Dhalf := 4 * U^102
      0 < (m i : ℝ) ∧ 0 < q ∧ 0 < Dhalf ∧ (m i : ℝ) * Dhalf ≤ q ∧
      0 ≤ tol ∧ ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1 ∧
      tol < 1 ∧ (3 / log 2) * tol + Dhalf⁻¹ < 1 := by
  filter_upwards [moving_cost_profile h hk hα 0,
    h.m_top.eventually (eventually_gt_atTop 0)] with i cost hm
  intro U q tol Dhalf
  exact ⟨Nat.cast_pos.mpr hm, cost.hq, cost.hA, cost.hbig (m i) (by simp),
    by unfold tol; positivity, cost.hfinal _ le_rfl, cost.htol, cost.hsmall⟩

end Q484.Quant
