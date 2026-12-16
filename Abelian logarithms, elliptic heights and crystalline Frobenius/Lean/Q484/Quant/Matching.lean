import Q484.Stopping.Threshold
import Q484.Quant.GroupBudget

namespace Q484.Quant
open Q484.Stopping Filter
open scoped Classical

theorem matching_upper {G Z : Type} (s : Finset G) (u : Finset Z)
    (E : G → Z → Prop) {A D a : ℝ} (hD : 0 < D)
    (hs : s.Nonempty) (hu : u.Nonempty)
    (upper : ∀ z ∈ u, ((s.filter (fun g => E g z)).card : ℝ) / s.card ≤ A * D ^ (-a)) :
    ∀ z ∈ u, 3 * (u.card * (s.filter (fun g => E g z)).card) <
      s.card * successThreshold (3 * A + 1) (2 * a) D u.card := by
  intro z hz
  have hG : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hZ : (0 : ℝ) < u.card := by exact_mod_cast Finset.card_pos.mpr hu
  have hceil : (3 * A + 1) * D ^ (-a) ≤
      (successThreshold (3 * A + 1) (2 * a) D u.card : ℝ) / u.card := by
    rw [le_div_iff₀ hZ, successThreshold, show -(2 * a) / 2 = -a by ring]
    exact Nat.le_ceil _
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upper z hz)
    (by norm_num : (0 : ℝ) ≤ 3))
    (lt_of_lt_of_le (show 3 * (A * D ^ (-a)) < (3 * A + 1) * D ^ (-a) by
      linarith [Real.rpow_pos_of_pos hD (-a)]) hceil)
  rw [← mul_div_assoc, div_lt_div_iff₀ hG hZ] at h
  have hr : (3 : ℝ) * (u.card * ((s.filter (fun g => E g z)).card : ℝ)) <
      s.card * (successThreshold (3 * A + 1) (2 * a) D u.card : ℝ) := by
    convert h using 1 <;> ring
  exact_mod_cast hr

end Q484.Quant
