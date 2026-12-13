import Mathlib
open Finset
open scoped Classical
namespace Gaps.Density

theorem transfer {A I : Type*} (S : Finset A) (T : Finset I)
    (w : A → I → ℝ) (P Q : A → I → Prop) (E : A → I → ℝ)
    (hn : ∀ a ∈ S, ∀ n ∈ T, 0 ≤ w a n)
    (he : ∀ a ∈ S, ∀ n ∈ T, 0 ≤ E a n)
    (bad : ∀ a ∈ S, ∀ n ∈ T, ¬ Q a n → w a n ≤ E a n)
    {mass loss sq : ℝ}
    (first : mass ≤ ∑ a ∈ S, ∑ n ∈ T, if P a n then w a n else 0)
    (cost : ∑ a ∈ S, ∑ n ∈ T, E a n ≤ loss)
    (second : ∑ n ∈ T, (∑ a ∈ S, w a n)^2 ≤ sq)
    (h : loss ≤ mass) :
    (mass-loss)^2 ≤ ((T.filter fun n => ∃ a ∈ S, P a n ∧ Q a n).card : ℝ) * sq := by
  let U := T.filter fun n => ∃ a ∈ S, P a n ∧ Q a n
  have sub : U ⊆ T := filter_subset _ _
  have l : mass-loss ≤ ∑ n ∈ U, ∑ a ∈ S, w a n := by
    apply (sub_le_sub first cost).trans
    rw [sum_comm, sum_comm (f := E), ← sum_sub_distrib]
    unfold U
    rw [sum_filter]
    apply sum_le_sum
    intro n nt
    split
    · exact (sub_le_self _ (sum_nonneg fun a ha => he a ha n nt)).trans
        (sum_le_sum fun a ha => by split <;> first | exact le_rfl | exact hn a ha n nt)
    · next no =>
        rw [← sum_sub_distrib]
        exact sum_nonpos fun a ha => sub_nonpos.mpr (by
          split
          · next yes => exact bad a ha n nt (fun q => no ⟨a,ha,yes,q⟩)
          · exact he a ha n nt)
  apply (pow_le_pow_left₀ (sub_nonneg.mpr h) l 2).trans
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun n => ∑ a ∈ S, w a n)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans second)
    (Nat.cast_nonneg _))
#print axioms transfer
end Gaps.Density
