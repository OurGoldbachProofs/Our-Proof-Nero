import GapsMeanPair
import GapsMeanProd
open Finset
namespace Gaps

theorem collect_bound (D : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    ∀ y : ℕ, 1 ≤ y →
    ∑ A ∈ (range (y+1)).powersetCard D, (1 + ∑ a ∈ A, ∑ b ∈ A,
      (if a < b then diffWeight P C (b-a) else 0)) ≤ B * (y:ℝ)^D := by
  obtain ⟨B,hB,bound⟩ := diffWeight_bound hc
  refine ⟨2^D + 2^(D-1) * B, by positivity, ?_⟩
  intro P hp y hy
  have h : (y:ℝ)+1 ≤ 2*y := by
    have : (1:ℝ) ≤ y := by exact_mod_cast hy
    linarith
  rw [sum_add_distrib,add_mul]
  apply add_le_add
  · rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_range, ← mul_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h D)
    exact_mod_cast Nat.choose_le_pow (y+1) D
  by_cases hd : 2 ≤ D
  · refine le_trans (pair_sum_bound hy hd _ (diffWeight_nonneg P hc)) ?_
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h (D-1))
      (bound P hp y) (sum_nonneg fun i _ => diffWeight_nonneg P hc i) (by positivity)) ?_
    rw [mul_pow]
    have he : (y:ℝ)^D = (y:ℝ)^(D-1) * y := by
      rw [← pow_succ,show D-1+1 = D by omega]
    rw [he]
    exact le_of_eq (by ring)
  · refine le_trans (b := (0:ℝ)) (le_of_eq ?_) (by positivity)
    refine sum_eq_zero fun A hA => sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    have he : A.card ≤ 1 := by rw [(mem_powersetCard.mp hA).2]; omega
    have hab : a = b := card_le_one.mp he a ha b hb
    simp [hab]
#print axioms collect_bound
end Gaps
