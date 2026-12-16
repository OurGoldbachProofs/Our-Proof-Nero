import Mathlib

namespace Q484.Stopping
open Filter
open scoped Classical

/-- The factor three in the averaging argument is absorbed by half
the exponent saving, uniformly in the choice of complements. -/
theorem threshold_gap {A c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ D : ℝ in atTop, 3 * (A * D ^ (-a)) < c * D ^ (-a / 2) := by
  have h := tendsto_rpow_atTop (show 0 < a / 2 by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h.eventually (eventually_gt_atTop (3 * A / c))] with D hD hlarge
  have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlarge)
    (Real.rpow_pos_of_pos hD (-a))
  calc
    _ = 3 * A * D ^ (-a) := by ring
    _ < D ^ (a / 2) * c * D ^ (-a) := hmul
    _ = c * (D ^ (a / 2) * D ^ (-a)) := by ring
    _ = _ := by rw [← Real.rpow_add hD, show a / 2 + -a = -a / 2 by ring]

/-- Supply the upper-count premise in Main.moving_grid from the orbit
estimate and the success proportion. Both finite populations are nonempty. -/
theorem moving_threshold_upper {G C : ℕ → Type} (s : ∀ j, Finset (G j))
    (u : ∀ j, Finset (C j)) (threshold : ℕ → ℕ) (E : ∀ j, G j → C j → Prop)
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    {A c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (lower : ∀ᶠ j in atTop, (u j).Nonempty ∧
      c * D j ^ (-a / 2) ≤ (threshold j : ℝ) / (u j).card)
    (upper : ∀ᶠ j in atTop, (s j).Nonempty ∧ ∀ z ∈ u j,
      (((s j).filter (fun g => E j g z)).card : ℝ) / (s j).card ≤
        A * D j ^ (-a)) :
    ∀ᶠ j in atTop, (u j).Nonempty ∧ ∀ z ∈ u j,
      3 * ((u j).card * ((s j).filter (fun g => E j g z)).card) <
        (s j).card * threshold j := by
  filter_upwards [lower, upper, hD.eventually (threshold_gap (A := A) hc ha)]
    with j hl hu gap
  refine ⟨hl.1, ?_⟩
  intro z hz
  have hs : (0 : ℝ) < (s j).card := by exact_mod_cast Finset.card_pos.mpr hu.1
  have ht : (0 : ℝ) < (u j).card := by exact_mod_cast Finset.card_pos.mpr hl.1
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu.2 z hz)
    (show (0 : ℝ) ≤ 3 by norm_num)) (gap.trans_le hl.2)
  rw [← mul_div_assoc, div_lt_div_iff₀ hs ht] at h
  have result : (3 : ℝ) * ((u j).card * (((s j).filter (fun g => E j g z)).card : ℝ)) <
      (s j).card * (threshold j : ℝ) := by
    convert h using 1 <;> ring
  exact_mod_cast result

/-- The least integral threshold meeting the prescribed success proportion. -/
noncomputable def successThreshold (c a D : ℝ) (n : ℕ) : ℕ :=
  ⌈c * D ^ (-a / 2) * n⌉₊

theorem successThreshold_le {c a D : ℝ} {n events : ℕ} (hn : 0 < n)
    (h : c * D ^ (-a / 2) ≤ (events : ℝ) / n) :
    successThreshold c a D n ≤ events := by
  exact Nat.ceil_le.mpr ((le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h)

theorem moving_ceil_upper {G C : ℕ → Type} (s : ∀ j, Finset (G j))
    (u : ∀ j, Finset (C j)) (E : ∀ j, G j → C j → Prop)
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    {A c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hu : ∀ᶠ j in atTop, (u j).Nonempty)
    (upper : ∀ᶠ j in atTop, (s j).Nonempty ∧ ∀ z ∈ u j,
      (((s j).filter (fun g => E j g z)).card : ℝ) / (s j).card ≤
        A * D j ^ (-a)) :
    ∀ᶠ j in atTop, (u j).Nonempty ∧ ∀ z ∈ u j,
      3 * ((u j).card * ((s j).filter (fun g => E j g z)).card) <
        (s j).card * successThreshold c a (D j) (u j).card := by
  refine moving_threshold_upper s u (fun j => successThreshold c a (D j) (u j).card)
    E D hD hc ha ?_ upper
  filter_upwards [hu] with j hj
  have hn : (0 : ℝ) < (u j).card := by exact_mod_cast Finset.card_pos.mpr hj
  exact ⟨hj, (le_div_iff₀ hn).mpr (Nat.le_ceil _)⟩

end Q484.Stopping
