import GapsMeanBase
import GapsMeanProd
open Finset
namespace Gaps
noncomputable section

private def localPair (p : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.1 < x.2 ∧ p ∣ x.2 - x.1 then 1 + 2/(p:ℝ) else 1

private theorem local_one (p : ℕ) (x : ℕ × ℕ) : 1 ≤ localPair p x := by
  unfold localPair
  split <;> simp <;> positivity

private theorem local_upper (A : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (1 - ((A.image (· % p)).card : ℝ)/p) * ((1 - 1/(p:ℝ))^A.card)⁻¹ ≤
    (∏ x ∈ A ×ˢ A, localPair p x) ^ A.card := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pos : 0 < (p : ℝ) := by linarith
  have e : 0 < 1-1/(p:ℝ) := by rw [sub_pos,div_lt_iff₀ pos]; linarith
  by_cases hi : Set.InjOn (fun a : ℕ => a % p) ↑A
  · rw [card_image_of_injOn hi]
    apply le_trans _ (one_le_pow₀ (one_le_prod₀ (fun x _ => local_one p x)))
    rw [← div_eq_mul_inv, div_le_one (pow_pos e _)]
    have a := one_add_mul_le_pow (show -2 ≤ -(1/(p:ℝ)) by linarith) A.card
    rw [← sub_eq_add_neg] at a
    simpa only [div_eq_mul_inv, one_mul, mul_neg, sub_eq_add_neg] using a
  · have hex : ∃ a ∈ A, ∃ b ∈ A, a < b ∧ p ∣ b-a := by
      unfold Set.InjOn at hi
      push Not at hi
      obtain ⟨a,ha,b,hb,eq,ne⟩ := hi
      rcases ne.lt_or_gt with lt|gt
      · exact ⟨a,ha,b,hb,lt,(Nat.modEq_iff_dvd' lt.le).mp eq⟩
      · exact ⟨b,hb,a,ha,gt,(Nat.modEq_iff_dvd' gt.le).mp eq.symm⟩
    obtain ⟨a,ha,b,hb,lt,d⟩ := hex
    have hh : (1-1/(p:ℝ))⁻¹ ≤ ∏ x ∈ A ×ˢ A, localPair p x := by
      have mem : (a,b) ∈ A ×ˢ A := mem_product.mpr ⟨ha,hb⟩
      rw [← mul_prod_erase _ _ mem]
      refine le_trans ?_ (le_mul_of_one_le_right (le_trans zero_le_one (local_one p _))
        (one_le_prod₀ fun x _ => local_one p x))
      simp only [localPair,if_pos (And.intro lt d)]
      rw [inv_le_iff_one_le_mul₀ e]
      field_simp
      nlinarith
    rw [← inv_pow]
    apply le_trans (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
    exact pow_le_pow_left₀ (by positivity) hh _

theorem pair_product_upper (P A : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    singular P A ≤ (∏ x ∈ A ×ˢ A, if x.1 < x.2 then diffWeight P 2 (x.2-x.1) else 1)^A.card := by
  unfold singular
  refine le_trans (Finset.prod_le_prod₀ (fun p h => singular_factor_nonneg A (hp p h))
    (fun p h => local_upper A (hp p h))) ?_
  rw [prod_pow, prod_comm]
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro x _
  by_cases l : x.1 < x.2 <;> simp [localPair,l,diffWeight]
end
end Gaps
