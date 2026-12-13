import GapsOverlapCRT
open Finset
namespace Gaps.Overlap

private theorem crt_tensor_aux (A : Finset ℕ) (N X : ℕ) (r s : ℕ → ℝ)
    (Q J : Finset ℕ) (hq : ∀ p ∈ Q, Nat.Prime p) (hj : ∀ p ∈ J, Nat.Prime p)
    (dis : Disjoint Q J) :
    |(∑ n ∈ Ioc N (N+X), (if ∀ p ∈ J, ∃ a ∈ A, p ∣ n+a then (1:ℝ) else 0) *
      ∏ p ∈ Q, if ∃ a ∈ A, p ∣ n+a then r p else s p)
      - (X:ℝ) * (∏ p ∈ J, ((A.image (· % p)).card : ℝ) / p) *
        ∏ p ∈ Q, (s p + (r p - s p) * (((A.image (· % p)).card : ℝ) / p))|
      ≤ (∏ p ∈ J, (p:ℝ)) * ∏ p ∈ Q, (|s p| + |r p - s p| * p) := by
  induction Q using Finset.induction_on generalizing J with
  | empty => simpa only [prod_empty, mul_one] using crt_error_Ioc J A N X hj
  | @insert p Q hp ih =>
    have hq' : ∀ q ∈ Q, Nat.Prime q := fun q h => hq q (mem_insert_of_mem h)
    obtain ⟨pj,d⟩ := disjoint_insert_left.mp dis
    have hd : Disjoint Q (insert p J) := disjoint_insert_right.mpr ⟨hp,d⟩
    have hj' : ∀ q ∈ insert p J, Nat.Prime q := by
      intro q h
      rcases mem_insert.mp h with rfl|h
      · exact hq _ (mem_insert_self ..)
      · exact hj _ h
    let part (S : Finset ℕ) (n : ℕ) := (if ∀ q ∈ S, ∃ a ∈ A, q ∣ n+a then (1:ℝ) else 0) *
        ∏ q ∈ Q, if ∃ a ∈ A, q ∣ n+a then r q else s q
    have step (n : ℕ) :
        (if ∀ q ∈ J, ∃ a ∈ A, q ∣ n+a then (1:ℝ) else 0) *
          (∏ q ∈ insert p Q, if ∃ a ∈ A, q ∣ n+a then r q else s q) =
        s p * part J n + (r p - s p) * part (insert p J) n := by
      unfold part
      rw [prod_insert hp]
      by_cases x : ∃ a ∈ A, p ∣ n+a <;>
        simp only [forall_mem_insert,x,ite_true,ite_false,true_and,false_and] <;> ring
    rw [sum_congr rfl (fun n _ => step n),sum_add_distrib,← mul_sum,← mul_sum,
      prod_insert hp,prod_insert hp]
    have u := ih J hq' hj d
    have v := ih (insert p J) hq' hj' hd
    rw [prod_insert pj,prod_insert pj] at v
    have helper (a b x y z w c : ℝ) (hu : |a - x * y| ≤ z * w)
        (hv : |b - x * c * y| ≤ (p:ℝ) * z * w) :
        |s p * a + (r p - s p) * b - x * ((s p + (r p - s p) * c) * y)| ≤
        z * ((|s p| + |r p - s p| * p) * w) := by
      rw [show s p * a + (r p - s p) * b - x * ((s p + (r p - s p) * c) * y) =
          s p * (a - x*y) + (r p - s p) * (b - x*c*y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (s p)),
        mul_le_mul_of_nonneg_left hv (abs_nonneg (r p - s p))]
    apply helper _ _ _ _ _ _ _ u
    convert v using 2
    ring

theorem crt_tensor (Q A : Finset ℕ) (N X : ℕ) (hp : ∀ p ∈ Q, Nat.Prime p) (r s : ℕ → ℝ) :
    |(∑ n ∈ Ioc N (N+X), ∏ p ∈ Q, if ∃ a ∈ A, p ∣ n+a then r p else s p)
      - (X:ℝ) * ∏ p ∈ Q, (s p + (r p - s p) * (((A.image (· % p)).card : ℝ) / p))|
      ≤ ∏ p ∈ Q, (|s p| + |r p - s p| * p) := by
  simpa using crt_tensor_aux A N X r s Q ∅ hp (by simp) (by simp)
#print axioms crt_tensor
end Gaps.Overlap

