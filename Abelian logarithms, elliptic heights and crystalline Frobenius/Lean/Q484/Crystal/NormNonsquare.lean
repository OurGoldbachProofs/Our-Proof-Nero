import Mathlib

namespace Q484.Crystal

open Filter

/-- Once the gap between consecutive squares exceeds the fixed
discriminant defect, the translated norm cannot be a square. -/
theorem norm_nonsquare_of_large (t n : ℤ) (h : t ^ 2 < 4 * n)
    (m : ℤ) (hm : 4 * n - t ^ 2 - t ≤ m) (hm₀ : 0 ≤ m) (b : ℤ) :
    b ^ 2 ≠ m ^ 2 + t * m + n := by
  intro he
  have hp : 0 ≤ 2 * m + t := by linarith
  have hl : (2 * m + t) ^ 2 < |2 * b| ^ 2 := by
    rw [sq_abs]
    nlinarith
  have hu : |2 * b| ^ 2 < (2 * m + t + 1) ^ 2 := by
    rw [sq_abs]
    nlinarith
  have hs : 2 * m + t < |2 * b| := by
    by_contra! hn
    exact (not_le_of_gt hl) (pow_le_pow_left₀ (abs_nonneg _) hn 2)
  exact (not_le_of_gt hu) (pow_le_pow_left₀ (by omega) (by omega) 2)

theorem norm_nonsquare (t n : ℤ) (h : t ^ 2 < 4 * n) :
    ∀ᶠ m : ℤ in atTop, ∀ b : ℤ, b ^ 2 ≠ m ^ 2 + t * m + n := by
  filter_upwards [eventually_ge_atTop (4 * n - t ^ 2 - t), eventually_ge_atTop (0 : ℤ)]
    with m hm hm₀
  exact norm_nonsquare_of_large t n h m hm hm₀

end Q484.Crystal
