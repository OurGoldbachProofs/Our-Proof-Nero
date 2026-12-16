import Mathlib

namespace Q484.Compression
open Polynomial

variable {m : ℕ} (s : Finset (Fin m)) (z : Fin m → ℂ) (R : ℝ)
    (hR : 1 ≤ R) (hz : ∀ j, ‖z j‖ ≤ R)

include hR hz

theorem lagrange_coeff_bound (k : ℕ) :
    ‖(∏ j ∈ s, (X - C (z j))).coeff k‖ ≤ (R + 1)^s.card := by
  have hr : 0 ≤ R := le_trans zero_le_one hR
  induction s using Finset.induction_on generalizing k with
  | empty =>
    by_cases hk : k = 0 <;> simp [coeff_one, hk]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, sub_mul, coeff_sub,
      coeff_C_mul, pow_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, mul_add, mul_one, add_comm ((R + 1)^s.card * R), mul_comm _ R]
    refine add_le_add ?_ (mul_le_mul (hz j) (ih k) (norm_nonneg _) hr)
    cases k with
    | zero =>
      rw [mul_comm (X : ℂ[X]), ← pow_one (X : ℂ[X]), coeff_mul_X_pow']
      simp
      positivity
    | succ k =>
      rw [coeff_X_mul]
      exact ih k

theorem normalized_lagrange_coeff_bound (i : Fin m) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ j ∈ s, δ ≤ ‖z i - z j‖) (k : ℕ) :
    ‖((∏ j ∈ s, (X - C (z j))) * C (∏ j ∈ s, (z i - z j))⁻¹).coeff k‖ ≤
      (R + 1)^s.card * (δ^s.card)⁻¹ := by
  rw [coeff_mul_C, norm_mul, norm_inv, norm_prod]
  refine mul_le_mul (lagrange_coeff_bound s z R hR hz k) ?_ (by positivity)
    (by positivity)
  rw [← one_div, ← one_div (δ ^ s.card)]
  apply one_div_le_one_div_of_le (by positivity)
  simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => δ)
    (g := fun j => ‖z i - z j‖) (fun _ _ => hδ.le) hsep

end Q484.Compression



