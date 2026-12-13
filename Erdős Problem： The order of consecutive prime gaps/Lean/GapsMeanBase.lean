import Mathlib
namespace Gaps
open Finset
noncomputable def singular (P A : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - ((A.image (· % p)).card : ℝ)/p) * ((1 - 1/(p:ℝ))^A.card)⁻¹

theorem singular_factor_nonneg (A : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ (1 - ((A.image (· % p)).card : ℝ)/p) * ((1 - 1/(p:ℝ))^A.card)⁻¹ := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have H : (A.image (· % p)).card ≤ p := by
    simpa using card_le_card (show (A.image (· % p)) ⊆ range p from by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt a hp.pos))
  have pp : 0 < (p : ℝ) := by linarith
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one pp).mpr (by exact_mod_cast H)))
    (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr ((div_le_one pp).mpr h)) _))

theorem singular_nonneg (P A : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) : 0 ≤ singular P A :=
  prod_nonneg fun p h => singular_factor_nonneg A (hp p h)
end Gaps
