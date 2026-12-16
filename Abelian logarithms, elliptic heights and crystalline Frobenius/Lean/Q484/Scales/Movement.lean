import Q484.Scales.GroupLower
import Q484.Scales.GroupSize

namespace Q484.Scales
open Filter

theorem moving_parameters {b d : ℕ} {j : ℕ → ℕ} {c a : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hc1 : c ≤ 1) (ha : 1 / (b : ℝ) ≤ a)
    (hj : ∀ᶠ r in atTop, j r < d) :
    ∀ᶠ r in atTop, let y := window b r (j r)
                    let t := count b r (j r)
                    ∀ N : ℕ, c * y / Real.log y ≤ N → 16 * t ≤ N →
                      ∃ k : ℕ, ∃ x : ℝ, 8 * (t * k) ≤ N ∧ 0 ≤ x ∧ x ≤ 1 ∧
                        x ≤ k * (1 / (2 * y : ℝ)) ∧
                        (degree b r (j r) : ℝ)^(-a/2) ≤ (x/2)^t := by
  have hl : ∀ᶠ r in atTop, 1 ≤ Real.log (window b r (j r) : ℝ) := by
    refine along_stages hj (P := fun r i => 1 ≤ Real.log (window b r i : ℝ)) ?_
    intro i _
    exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (window_top hb i))).eventually (eventually_ge_atTop 1)
  filter_upwards [hl, group_lower hb hc ha hj, eventually_ge_atTop 1] with r hlog hp hr
  intro y t N hN hNt
  obtain ⟨k, hk, h0, h1, hx⟩ := group_size c hc hc1 y t N (pow_pos hr _) (pow_pos hr _)
    hlog hN hNt
  exact ⟨k, _, hk, h0, h1, hx, hp⟩

end Q484.Scales
