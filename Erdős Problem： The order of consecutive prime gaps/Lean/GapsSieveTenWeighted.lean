import GapsSieveTenExpand
open Finset
namespace Gaps.Sieve

theorem ten_weighted {α : Type} [DecidableEq α] {A : Finset α}
    {f : α → α → ℝ} {g : α → ℝ} {E : ℝ}
    (h : (∑ d ∈ A, ∑ e ∈ A, |f d e - if d=e then g d else 0|) ≤ E)
    {C : ℝ} {y : α → ℝ} (bound : ∀ d ∈ A, |y d| ≤ C) :
    |(∑ d ∈ A, ∑ e ∈ A, y d * y e * f d e) - ∑ d ∈ A, (y d)^2 * g d| ≤ C^2 * E := by
  have eq : (∑ d ∈ A, (y d)^2 * g d) =
      ∑ d ∈ A, ∑ e ∈ A, y d * y e * (if d=e then g d else 0) := by
    apply sum_congr rfl
    intro d hd
    simp [← ite_mul, mul_ite,hd, pow_two]
  rw [eq,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  rw [← mul_sub,abs_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (bound d hd) (bound e he) (abs_nonneg _)
    ((abs_nonneg _).trans (bound d hd))) (abs_nonneg _)
#print axioms ten_weighted
end Gaps.Sieve
