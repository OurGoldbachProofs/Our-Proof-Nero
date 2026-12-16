import Q484.Scales.Base
import Q484.Scales.Labels

namespace Q484.Scales
open Filter

theorem window_label_quotient {b d r j : ℕ} (hb : 0 < b) (hj : j ≤ d)
    (w f : ℕ) (hr : 6 * f + 2 * w + 4 ≤ r)
    {Λ m : ℕ} (hpos : 0 < Λ) (hΛ : Λ ≤ 2 ^ (window b r j ^ 2))
    (hm : level b d r ≤ m) :
    ((2 * Λ + 1) ^ f) ^ 2 * 2 ^ (window b r j ^ 2) ≤ m / Λ ^ w := by
  have hr' : 1 ≤ r := by omega
  have hy : 2 ≤ window b r j := by
    have h : 1 ≤ 4 * b * step b j := Nat.mul_pos (by omega) (step_pos hb j)
    exact (show 2 ≤ r by omega).trans (by simpa [window] using Nat.pow_le_pow_right hr' h)
  apply label_square_le_quotient f w _ _ _ hy hpos hΛ
  refine le_trans ?_ hm
  unfold level
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (Nat.mul_le_mul_left _ hr) ?_
  unfold window
  rw [← pow_mul, ← pow_succ, show 4 * b * step b j * 2 = 8 * b * step b j by ring]
  exact Nat.pow_le_pow_right hr' (cap_gt hb hj)

theorem eventually_window_label_quotient {b : ℕ} (hb : 0 < b) (d w f : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ j ≤ d, ∀ Λ : ℕ, 0 < Λ → Λ ≤ 2 ^ (window b r j ^ 2) →
      ∀ m : ℕ, level b d r ≤ m →
        ((2 * Λ + 1) ^ f) ^ 2 * 2 ^ (window b r j ^ 2) ≤ m / Λ ^ w := by
  filter_upwards [eventually_ge_atTop (6 * f + 2 * w + 4)] with r hr
  intro j hj Λ hpos hΛ m hm
  exact window_label_quotient hb hj w f hr hpos hΛ hm

end Q484.Scales
