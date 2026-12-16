import Q484.Scales.Groups
import Q484.Scales.Assembly

namespace Q484.Scales

open Filter

theorem group_lower {b d : ℕ} {j : ℕ → ℕ} {c a : ℝ}
    (hb : 0 < b) (hc : 0 < c) (ha : 1 / (b : ℝ) ≤ a)
    (hj : ∀ᶠ r in atTop, j r < d) :
    ∀ᶠ r in atTop, (degree b r (j r) : ℝ) ^ (-a / 2) ≤
      (c / (32 * (count b r (j r) : ℝ) * Real.log (window b r (j r))) / 2) ^
        count b r (j r) := by
  refine along_stages hj (P := fun r i => (degree b r i : ℝ) ^ (-a / 2) ≤
    (c / (32 * (count b r i : ℝ) * Real.log (window b r i)) / 2) ^
      count b r i) ?_
  intro i _
  filter_upwards [(degree_top hb i).eventually (eventually_ge_atTop 1),
    eventually_groups b (step b i) hb (step_pos hb i) (c / 64) (by positivity)]
    with r hdeg hg
  have h1 : (1 : ℝ) ≤ degree b r i := by exact_mod_cast hdeg
  refine (Real.rpow_le_rpow_of_exponent_le h1
    (show -a / 2 ≤ -(1 / (b : ℝ)) / 2 by linarith)).trans ?_
  have hdiv (t y : ℝ) : c / (32 * t * y) / 2 = (c / 64) / (t * y) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hdiv]
  simpa only [degree, count, window, Nat.cast_pow] using hg

end Q484.Scales
