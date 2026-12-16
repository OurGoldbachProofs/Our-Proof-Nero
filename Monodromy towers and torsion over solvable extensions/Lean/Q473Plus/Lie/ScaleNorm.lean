import Mathlib

namespace Q473Plus.Lie.Triple

variable {A : Type*} [NormedField A]

theorem scale_error {π q e : A} {s : ℕ} (hπ : π ≠ 0) (hq : q = π ^ s)
    (hlt : ‖π‖ < 1) (he : ‖e‖ ≤ ‖π‖ ^ (12 * s)) :
    ‖e / q ^ 2‖ ≤ ‖q‖ ^ 10 ∧ ‖e / q ^ 2‖ ≤ ‖q‖ ^ 4 := by
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (hq.symm ▸ pow_ne_zero s hπ)
  have hle : ‖q‖ ≤ 1 := by
    rw [hq, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hlt.le
  have main : ‖e / q ^ 2‖ ≤ ‖q‖ ^ 10 := by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hpos 2), ← pow_add, hq, norm_pow,
      ← pow_mul, Nat.mul_comm s]
    exact he
  exact ⟨main, main.trans (pow_le_pow_of_le_one hpos.le hle (by decide : 4 ≤ 10))⟩

theorem mulVec_bound [IsUltrametricDist A] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ A) (x : κ → A) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, ‖M i j‖ ≤ c) : ‖M.mulVec x‖ ≤ c * ‖x‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).mpr
  intro i
  have bound (S : Finset κ) : ‖∑ j ∈ S, M i j * x j‖ ≤ c * ‖x‖ := by
    induction S using Finset.induction_on with
    | empty => simpa using mul_nonneg hc (norm_nonneg x)
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      rw [norm_mul]
      exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc
  exact bound Finset.univ

end Q473Plus.Lie.Triple
