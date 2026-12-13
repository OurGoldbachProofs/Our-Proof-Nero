import GapsOverlapMertens

open Finset
namespace SymPrime.Sieve

theorem log_occupied (A : Finset ℕ) (z : ℕ) (hz : 2 ≤ z) :
    (∑ p ∈ (z+1).primesBelow.filter (fun p => A.card < p),
      ((A.image (· % p)).card : ℝ) / p * Real.log p) ≤
      Real.log ((z ^ (4*A.card) : ℕ) : ℝ) / 2 := by
  have hn : ∀ p ∈ (z+1).primesBelow, 0 ≤ Real.log p / p := by
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
    exact div_nonneg (Real.log_nonneg h) (by positivity)
  calc
    _ ≤ ∑ p ∈ (z+1).primesBelow.filter (fun p => A.card < p),
        (A.card:ℝ) * (Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      have h : ((A.image (· % p)).card:ℝ) ≤ (A.card:ℝ) := by
        exact_mod_cast (Finset.card_image_le (s := A) (f := (· % p)))
      calc
        _ = ((A.image (· % p)).card:ℝ) * (Real.log p / p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (hn p (mem_filter.mp hp).1)
    _ ≤ (A.card:ℝ) * (2 * Real.log z) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p hp _ => hn p hp)).trans (Gaps.Overlap.logPrimeSum z hz))
        (by positivity)
    _ = _ := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
#print axioms log_occupied
end SymPrime.Sieve
