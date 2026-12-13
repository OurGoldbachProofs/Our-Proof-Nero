import GapsMeanLower
import GapsMeanPower
import GapsMeanUpper
import GapsMeanCollect
open Finset
namespace Gaps

theorem singular_dom (P A : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    singular P A ≤ 1 + ∑ a ∈ A, ∑ b ∈ A,
      (if a < b then diffWeight P (3^(A.card*A.card*A.card)) (b-a) else 0) := by
  classical
  let f := fun x : ℕ × ℕ => if x.1 < x.2 then diffWeight P 2 (x.2-x.1) else 1
  let g := fun a b : ℕ => if a < b then diffWeight P (3^(A.card*A.card*A.card)) (b-a) else 0
  have hg : ∀ a b, 0 ≤ g a b := by
    intro a b
    unfold g
    split
    · exact diffWeight_nonneg _ (by positivity) _
    · exact le_rfl
  have sum : ∀ a, 0 ≤ ∑ b ∈ A, g a b := fun a => sum_nonneg fun b _ => hg a b
  refine le_trans (pair_product_upper P A hp) ?_
  change (∏ x ∈ A ×ˢ A, f x)^A.card ≤ 1 + ∑ a ∈ A, ∑ b ∈ A, g a b
  by_cases h : A.Nonempty
  · obtain ⟨x,hx,max⟩ := exists_max_image (A ×ˢ A) f (h.product h)
    have nn : ∀ x, 0 ≤ f x := by
      intro x
      unfold f
      split
      · exact diffWeight_nonneg _ (by norm_num) _
      · exact zero_le_one
    have le := prod_le_prod₀ (s := A ×ˢ A) (fun a _ => nn a) max
    rw [prod_const,card_product] at le
    apply le_trans (pow_le_pow_left₀ (prod_nonneg (fun a _ => nn a)) le A.card)
    rw [← pow_mul]
    unfold f
    split
    · next lt =>
      apply le_trans (diffWeight_power _ P hp _)
      have m := mem_product.mp hx
      have p := single_le_sum (fun a _ => sum a) m.1
      have q := single_le_sum (fun b _ => hg x.1 b) m.2
      rw [show g x.1 x.2 = _ from if_pos lt] at q
      linarith
    · rw [one_pow]
      exact le_add_of_nonneg_right (sum_nonneg fun a _ => sum a)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem singular_mean (K : ℕ) : ∃ C:ℝ, 0<C ∧ ∀P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    ∀ y : ℕ, 1 ≤ y → ∀ D ≤ K, ∑ A ∈ (Finset.range (y+1)).powersetCard D, singular P A ≤ C * (y:ℝ)^D := by
  choose B pos bound using fun D : ℕ => collect_bound D (3^(D*D*D)) (by positivity)
  refine ⟨1 + ∑ d ∈ range (K+1), B d,
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (pos i).le),?_⟩
  intro P hp y hy D hd
  apply le_trans _ (mul_le_mul_of_nonneg_right (show B D ≤ 1 + ∑ d ∈ range (K+1), B d by
    have := single_le_sum (fun i _ => (pos i).le) (show D ∈ range (K+1) from mem_range.mpr (by omega))
    linarith) (pow_nonneg (Nat.cast_nonneg y) D))
  apply le_trans _ (bound D P hp y hy)
  apply sum_le_sum
  intro A hA
  simpa only [(mem_powersetCard.mp hA).2] using singular_dom P A hp
#print axioms singular_mean
end Gaps
