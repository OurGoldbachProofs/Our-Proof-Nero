import Mathlib

namespace Q484.Stopping

open Nat Finset

/-- A finite dyadic estimate using the central binomial coefficient. -/
theorem dyadic_supply (n k : ℕ) (hn : 512 ≤ n)
    (hb : n * ((2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) * (2*n)^k) ≤ 4^n) :
    k < ((Ioc n (2*n)).filter Nat.Prime).card := by
  let s := (range (2*n/3+1)).filter Nat.Prime
  let t := (Ioc n (2*n)).filter Nat.Prime
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hpos : 1 ≤ 2*n := by omega
  have hf : ∀ p, f p ≤ 2*n := fun _ => Nat.pow_factorization_choose_le hpos
  have he : n.centralBinom = (∏ p ∈ s, f p) * ∏ p ∈ t, f p := by
    have hd : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro p hp ht
      have hh := mem_range.mp (mem_filter.mp hp).1
      have := (mem_Ioc.mp (mem_filter.mp ht).1).1
      omega
    rw [← prod_union hd, ← n.prod_pow_factorization_centralBinom]
    -- Keep the factorization function fixed while enlarging the support.
    symm
    apply Finset.prod_subset
    · intro p hp
      rw [mem_range]
      rcases mem_union.mp hp with h | h
      · have := mem_range.mp (mem_filter.mp h).1
        omega
      · have := (mem_Ioc.mp (mem_filter.mp h).1).2
        omega
    intro p hp hnot
    have hu := mem_range.mp hp
    unfold f
    by_cases h : p.Prime
    · have hl : 2*n/3 < p := by
        by_contra! hle
        exact hnot (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)))
      have hm : p ≤ n := by
        by_contra! hgt
        exact hnot (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, by omega⟩, h⟩)))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (show 2 < n by omega) hm (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero]
  have ha : (∏ p ∈ s, f p) ≤ (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod (fun p _ => hf p)).trans ?_
      rw [Finset.prod_const]
      apply Nat.pow_le_pow_right hpos
      have hc : (Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by simp
      refine le_trans (Finset.card_le_card ?_) hc.le
      intro p hp
      obtain ⟨hs, h⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, h⟩
    · apply le_trans _ (primorial_le_four_pow (2*n/3))
      refine le_trans (Finset.prod_le_prod (fun p hp => show f p ≤ p from ?_)) ?_
      · obtain ⟨hs, h⟩ := mem_filter.mp hp
        unfold f
        exact (Nat.pow_le_pow_right (mem_filter.mp hs).2.one_lt.le
          (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h)))).trans (pow_one p).le
      · exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ s)
          (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  by_contra! h
  have ht : (∏ p ∈ t, f p) ≤ (2*n)^k := by
    refine (Finset.prod_le_prod (fun p _ => hf p)).trans ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right hpos h
  have hm := Nat.four_pow_lt_mul_centralBinom n (by omega)
  rw [he] at hm
  exact hm.not_ge ((Nat.mul_le_mul_left n (Nat.mul_le_mul ha ht)).trans hb)

theorem conditioning_supply (n d k : ℕ) (hd : 0 < d) (hn : 512 ≤ n/d)
    (hb : n/d * ((2*(n/d)) ^ Nat.sqrt (2*(n/d)) * 4 ^ (2*(n/d)/3) *
      (2*(n/d))^k) ≤ 4^(n/d)) :
    k < ((Ioc (n/d) (2*n/d)).filter Nat.Prime).card := by
  refine lt_of_lt_of_le (dyadic_supply _ _ hn hb) (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hi, h⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu.trans ?_⟩, h⟩
  rw [Nat.le_div_iff_mul_le hd, mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

end Q484.Stopping




