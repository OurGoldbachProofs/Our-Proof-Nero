import Mathlib

namespace Q484.FourierCut
open Filter

theorem node_inverse_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (a : ℕ) :
    ∃ e : ℕ, a ≤ e ∧ ∀ᶠ m : ℕ in atTop, ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (∀ i j, ‖M i j‖ ≤ (m : ℝ)^a) → ∀ i j,
      ‖(A - A * (M - A⁻¹) * A) i j‖ ≤ (m : ℝ)^e := by
  let B := fun i j => ∑ k, ‖A i k‖ * (1 + ‖A⁻¹ k j‖)
  have hu : ∀ᶠ m : ℕ in atTop, ∀ i j, ‖A i j‖ + (∑ k, B i k * ‖A k j‖) ≤ (m : ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨a + 1, Nat.le_succ _, ?_⟩
  filter_upwards [hu, eventually_ge_atTop 1] with m hm hm1
  intro M hM i j
  have hr : 1 ≤ (m : ℝ)^a := one_le_pow₀ (by exact_mod_cast hm1)
  have hb (l : Fin d) : ‖(A * (M - A⁻¹)) i l‖ ≤ B i l * (m : ℝ)^a := by
    rw [Matrix.mul_apply]
    unfold B
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Matrix.sub_apply, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hM k l) (le_mul_of_one_le_right (norm_nonneg _) hr))) (norm_nonneg _)
  rw [pow_succ', Matrix.sub_apply, Matrix.mul_apply]
  refine (norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hm i j)
    (by positivity : 0 ≤ (m : ℝ)^a)))
  rw [add_mul, Finset.sum_mul]
  refine add_le_add (le_mul_of_one_le_right (norm_nonneg _) hr)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  rw [norm_mul, mul_right_comm (B i k)]
  exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

end Q484.FourierCut
