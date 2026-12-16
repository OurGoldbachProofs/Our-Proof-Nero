import Q484.Scales.Absorption
import Q484.Scales.UpperBudget

namespace Q484.Quant
open Filter Q484.Scales

set_option maxHeartbeats 1000000 in
theorem word_q {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {α : ℝ} (ha : 0 < α) (C : ℝ) :
    ∀ᶠ i in atTop,
      (auxU k (m i) : ℝ)^100 * ((m i : ℝ) * smoothR (m i)^C) +
        (auxU k (m i) : ℝ)^395 ≤ (upperQ α (m i) (D i) : ℝ) := by
  have hp : 0 < α / 2 := by positivity
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.absorb k 2 (↑(100 : ℕ)) C hp, h.absorb k 2 (↑(395 : ℕ)) 0 hp]
    with i hm hc hu
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at hc hu
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hb := hu.trans (le_mul_of_one_le_left (by positivity) hm')
  unfold upperQ
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [hb, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (m i))]

end Q484.Quant
