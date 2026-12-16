import Mathlib

namespace Q484.Smooth

open Filter

private theorem rankBudgetTerm {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 2 ≤ n) :
    x ^ 12 * ((x ^ 12) ^ n)⁻¹ ≤ (x ^ 4)⁻¹ := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ hx (by omega)

/-- Lines 529–534 with R = x^12 and q = m/N. The four weighted terms
    each cost at most x⁻⁴. A constant of either sign is allowed. -/
theorem rankBudget {C x q : ℝ} (hx : 1 ≤ x) (hC : 5 * |C| ≤ x)
    (hq : 0 ≤ q) (hsmall : q ≤ ((x ^ 12) ^ 19)⁻¹) :
    C * (x ^ 12 * (((x ^ 12) ^ 30)⁻¹ + ((x ^ 12) ^ 18)⁻¹ + q +
      ((x ^ 12) ^ 19)⁻¹) + (x ^ 4)⁻¹) ≤ (x ^ 3)⁻¹ := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq' := (mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ x ^ 12 by positivity)).trans (rankBudgetTerm hx 19 (by decide))
  calc
    _ ≤ |C| * (x ^ 12 * (((x ^ 12) ^ 30)⁻¹ + ((x ^ 12) ^ 18)⁻¹ + q +
        ((x ^ 12) ^ 19)⁻¹) + (x ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (5 * (x ^ 4)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simp only [mul_add]
      linarith only [hq', rankBudgetTerm hx 30 (by decide),
        rankBudgetTerm hx 18 (by decide), rankBudgetTerm hx 19 (by decide)]
    _ = 5 * |C| * (x ^ 4)⁻¹ := by ring
    _ ≤ x * (x ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (x ^ 3)⁻¹ := by rw [pow_succ x 3, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem rankBudget_eventually (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ 12 * (((x ^ 12) ^ 30)⁻¹ + ((x ^ 12) ^ 18)⁻¹ +
      ((x ^ 12) ^ 19)⁻¹ + ((x ^ 12) ^ 19)⁻¹) + (x ^ 4)⁻¹) ≤ (x ^ 3)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (5 * |C|)] with x hx hc
  exact rankBudget hx hc (by positivity) le_rfl

end Q484.Smooth
