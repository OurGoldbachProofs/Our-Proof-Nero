import Mathlib
namespace Q484.General

theorem mask_loss_budget {X r loss n c U waves len : ℕ}
    (hn : 0 < n) (hU : 0 < U)
    (hr : r ≤ X / (8 * U^500))
    (hcost : loss * n ≤ X * c)
    (hscale : waves * (len * c) * (8 * U^500) ≤ n) :
    r + waves * (len * loss) ≤ X / (4 * U^500) := by
  have hr' := (Nat.le_div_iff_mul_le (by positivity : 0 < 8 * U^500)).mp hr
  have hw : waves * (len * loss) * (8 * U^500) ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = waves * len * (8 * U^500) * (loss * n) := by ring
      _ ≤ waves * len * (8 * U^500) * (X * c) := Nat.mul_le_mul_left _ hcost
      _ = X * (waves * (len * c) * (8 * U^500)) := by ring
      _ ≤ X * n := Nat.mul_le_mul_left _ hscale
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * U^500)).mpr
  nlinarith only [hr', hw]

theorem mask_loss_budget_real {X r loss c U waves len : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hU : 0 < U)
    (hr : r ≤ X / (8 * U^500))
    (hcost : (loss:ℝ) * R^29 ≤ (X:ℝ) * c)
    (hscale : waves * (len * c) * (8 * U^500) ≤ ⌊R⌋₊^29) :
    r + waves * (len * loss) ≤ X / (4 * U^500) := by
  refine mask_loss_budget (pow_pos (Nat.floor_pos.mpr hR) 29) hU hr ?_ hscale
  have h : (⌊R⌋₊:ℝ)^29 ≤ R^29 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
  exact_mod_cast (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg loss)).trans hcost
end Q484.General
