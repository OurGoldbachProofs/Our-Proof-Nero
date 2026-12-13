import GapsSieveHarmBase
open Finset
namespace Gaps.Sieve
noncomputable section

theorem ten_expand (P : Finset ℕ) (f g : ℕ → ℝ)
    (err : ∀ p ∈ P, |f p - g p| ≤ 32 / (p:ℝ)^2) :
    |(∏ p ∈ P, f p) - (∏ p ∈ P, g p)| ≤
      ∑ D ∈ P.powerset.erase ∅, (∏ p ∈ D, 32 / (p:ℝ)^2) * |∏ p ∈ P \ D, g p| := by
  let h := fun D : Finset ℕ => (∏ p ∈ D, (f p - g p)) * ∏ p ∈ P \ D, g p
  have all : (∏ p ∈ P, f p) = ∑ D ∈ P.powerset, h D := by
    simpa [h] using (Finset.prod_add (fun p => f p - g p) g P)
  have empty : h ∅ = ∏ p ∈ P, g p := by simp [h]
  rw [all, ← empty, ← sum_erase_eq_sub (s := P.powerset) (f := h) (by simp : ∅ ∈ P.powerset)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro D hD
  have sub := mem_powerset.mp (mem_erase.mp hD).2
  unfold h
  rw [abs_mul, ← Real.norm_eq_abs, norm_prod]
  simp_rw [Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  clear hD
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D h ih =>
    rw [prod_insert h,prod_insert h]
    exact mul_le_mul (err _ (sub (mem_insert_self ..))) (ih (fun _ h => sub (mem_insert_of_mem h)))
      (prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

theorem ten_sum {α : Type} (A : Finset α) (P : Finset ℕ)
    (f g : α → α → ℕ → ℝ) (B C ε : ℝ) (b : 0 ≤ B)
    (err : ∀ d ∈ A, ∀ e ∈ A, ∀ p ∈ P, |f d e p - g d e p| ≤ 32 / (p:ℝ)^2)
    (wt : ∀ D : Finset ℕ, (∑ d ∈ A, ∑ e ∈ A, |∏ p ∈ P \ D, g d e p|) ≤ C^D.card * B)
    (tail : (∑ D ∈ P.powerset.erase ∅, ∏ p ∈ D, (32*C)/(p:ℝ)^2) ≤ ε) :
    (∑ d ∈ A, ∑ e ∈ A, |(∏ p ∈ P, f d e p) - (∏ p ∈ P, g d e p)|) ≤ ε * B := by
  apply (sum_le_sum (s := A) (fun d hd => sum_le_sum (s := A) (fun e he =>
    ten_expand P _ _ (err d hd e he)))).trans
  simp_rw [show ∀ d : α, (∑ e ∈ A, ∑ D ∈ P.powerset.erase ∅, (∏ p ∈ D, 32 / (p:ℝ)^2) *
    |∏ p ∈ P \ D, g d e p|) = _ from fun d => sum_comm]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right tail b)
  rw [sum_mul]
  apply sum_le_sum
  intro D _
  simp_rw [← mul_sum]
  have eq : (∏ p ∈ D, (32*C)/(p:ℝ)^2) = (∏ p ∈ D, 32 / (p:ℝ)^2) * C^D.card := by
    simp_rw [show ∀ p : ℕ, (32*C)/(p:ℝ)^2 = 32/(p:ℝ)^2*C from fun p => by ring]
    rw [prod_mul_distrib,prod_const]
  rw [eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (wt D) (prod_nonneg (fun _ _ => by positivity))

#print axioms ten_sum
end
end Gaps.Sieve
