import Mathlib
namespace Q484.General

theorem node_loss_budget {X r loss n c U waves len : ℕ}
    (hn : 0 < n) (hU : 0 < U)
    (hr : r ≤ X / (4 * U^500))
    (hcost : loss * n ≤ X * c)
    (hscale : waves * (len * c) * (4 * U^500) ≤ n) :
    r + waves * (len * loss) ≤ X / (2 * U^500) := by
  have hr' := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * U^500)).mp hr
  have hw : waves * (len * loss) * (4 * U^500) ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = waves * len * (4 * U^500) * (loss * n) := by ring
      _ ≤ waves * len * (4 * U^500) * (X * c) := Nat.mul_le_mul_left _ hcost
      _ = X * (waves * (len * c) * (4 * U^500)) := by ring
      _ ≤ X * n := Nat.mul_le_mul_left _ hscale
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * U^500)).mpr
  nlinarith only [hr', hw]

end Q484.General
