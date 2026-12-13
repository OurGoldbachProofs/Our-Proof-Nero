import GapsOverlapSieve
import GapsOverlapMertens
import GapsMeanBase
open Finset
namespace Gaps.Overlap

theorem uniform (A : Finset ℕ) (N z D : ℕ) (hz : 2 ≤ z) (hd : 1 < D)
    (mean : 2*(A.card:ℝ)*Real.log z ≤ Real.log D / 2) :
    (((Finset.Ioc N (2*N)).filter fun n => ∀ p ∈ (z+1).primesBelow, ∀ a ∈ A, ¬ p ∣ n+a).card : ℝ) ≤
      2 * N * Gaps.singular (z+1).primesBelow A / Real.log z ^ A.card + (D:ℝ)^8 := by
  have pr : ∀ p ∈ (z+1).primesBelow, Nat.Prime p := fun _ h => (Nat.mem_primesBelow.mp h).2
  have nn := singular_nonneg _ A pr
  have logz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have pos : ∀ p ∈ (z+1).primesBelow, 0 < 1 - 1/(p:ℝ) := by
    intro p h
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (pr p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p:ℝ))).mpr h1)
  by_cases lt : ∀ p ∈ (z+1).primesBelow, (A.image (· % p)).card < p
  · have hmean : ∑ p ∈ (z+1).primesBelow, ((A.image (· % p)).card : ℝ)/p * Real.log p ≤
        Real.log D / 2 := by
      calc
        _ ≤ (A.card : ℝ) * ∑ p ∈ (z+1).primesBelow, Real.log p / p := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun p hp => ?_
          have hl := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (pr p hp).one_lt.le)
          rw [div_mul_eq_mul_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) hl) (by positivity)
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (logPrimeSum z hz) (Nat.cast_nonneg (α:=ℝ) A.card)
          linarith
    have eq : (∏ p ∈ (z+1).primesBelow, (1 - ((A.image (· % p)).card : ℝ) / p)) =
        singular (z+1).primesBelow A * (∏ p ∈ (z+1).primesBelow, (1 - 1/(p:ℝ)))^A.card := by
      unfold singular
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun p h => by
        rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (pos p h).ne'),mul_one]
    rw [two_mul N]
    refine (sift_interval _ A N N D pr lt hd hmean).trans ?_
    rw [eq,← mul_assoc]
    refine add_le_add ?_ le_rfl
    have h := pow_le_pow_left₀ (prod_pos pos).le (primeProd z hz) A.card
    rw [div_pow, one_pow] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (N:ℝ) * singular (z+1).primesBelow A)).trans
      (by rw [← mul_div_assoc,mul_one])
  · push Not at lt
    obtain ⟨p,hp,big⟩ := lt
    letI : NeZero p := ⟨(pr p hp).ne_zero⟩
    have full : A.image (· % p) = range p := by
      apply eq_of_subset_of_card_le _ (by simpa using big)
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ (pr p hp).pos)
    have none : ((Ioc N (2*N)).filter fun n => ∀ q ∈ (z+1).primesBelow, ∀ a ∈ A, ¬ q ∣ n+a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      have mem : (-(n:ZMod p)).val ∈ A.image (· % p) := by
        rw [full]
        exact mem_range.mpr (ZMod.val_lt _)
      obtain ⟨a,ha,e⟩ := mem_image.mp mem
      rw [← ZMod.val_natCast, (ZMod.val_injective p).eq_iff] at e
      apply (mem_filter.mp hn).2 p hp a ha
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,e,add_neg_cancel]
    rw [none,card_empty,Nat.cast_zero]
    positivity

#print axioms uniform
end Gaps.Overlap
