import GapsMeanBase
open Finset
namespace Gaps

private theorem residue_factor_lower (D : ℕ) (p r : ℝ) (hp : 1 < p)
    (hr : 0 ≤ r) (hrD : r ≤ D) (hgap : 1 ≤ p - r) :
    Real.exp (-((D : ℝ)^2 * (D + 1)) * (p^2)⁻¹) ≤
      (1 - r / p) * ((1 - 1/p)^D)⁻¹ := by
  have pos : 0 < p := by linarith
  have gap : 0 < p - r := by linarith
  have ratio : p / (p-r) ≤ (D : ℝ)+1 := by
    apply (div_le_iff₀ gap).mpr
    nlinarith
  have loss : r/(p-r) - r/p ≤ (D : ℝ)^2 * (D+1) * (p^2)⁻¹ := by
    calc
      _ = r^2 * (p/(p-r)) * (p^2)⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr
  have num : Real.exp (-(r/(p-r))) ≤ 1-r/p := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm (1-r/p)]
    calc
      (1 : ℝ) = (r/(p-r) + 1) * (1-r/p) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by
        rw [sub_nonneg, div_le_iff₀ pos]; linarith)
  have small : 0 < 1-1/p := by
    rw [sub_pos, div_lt_iff₀ pos]; linarith
  have den : Real.exp ((D : ℝ)/p) ≤ ((1-1/p)^D)⁻¹ := by
    rw [show (D : ℝ)/p = -((D : ℝ)*(-(1/p))) by ring,
      Real.exp_neg, Real.exp_nat_mul]
    apply (inv_le_inv₀ (by positivity) (pow_pos small D)).mpr
    apply pow_le_pow_left₀ small.le
    linarith [Real.add_one_le_exp (-(1/p))]
  calc
    _ ≤ Real.exp (-(r/(p-r)) + (D : ℝ)/p) := by
      apply Real.exp_le_exp.mpr
      linarith [div_le_div_of_nonneg_right hrD pos.le]
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul num den (Real.exp_pos _).le ((Real.exp_pos _).le.trans num)

theorem singular_lower (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P A : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    A.card = D → (∀ p ∈ P, (A.image (· % p)).card < p) → c ≤ singular P A := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine ⟨Real.exp (-((D : ℝ)^2 * (D + 1)) * ∑' n : ℕ, ((n : ℝ)^2)⁻¹),
    Real.exp_pos _, ?_⟩
  intro P A prime card occ
  unfold singular
  rw [card]
  calc
    _ ≤ Real.exp (-((D : ℝ)^2 * (D + 1)) * ∑ n ∈ P, ((n : ℝ)^2)⁻¹) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left (hs.sum_le_tsum P (fun i _ => by positivity))
      exact neg_nonpos.mpr (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro p hp
      apply residue_factor_lower
      · exact_mod_cast (prime p hp).one_lt
      · positivity
      · exact_mod_cast (Finset.card_image_le.trans card.le)
      · rw [le_sub_iff_add_le, add_comm]
        exact_mod_cast occ p hp

#print axioms singular_lower
end Gaps

