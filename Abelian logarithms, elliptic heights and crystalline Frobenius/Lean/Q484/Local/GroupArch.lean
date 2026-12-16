import Q484.Local.InterpolationBound

namespace Q484.Local
open Polynomial

private theorem node_size {s T : ℕ} (ht : s ≤ T) (k : Fin s) :
    ‖rowNode ℂ k‖ ≤ (T : ℝ) := by
  rw [rowNode, ← Nat.cast_succ, Complex.norm_natCast]
  exact_mod_cast (show k.val + 1 ≤ T from k.isLt.trans_le ht)

private theorem node_diff_inv {s : ℕ} (j k : Fin s) :
    ‖(rowNode ℂ j - rowNode ℂ k)⁻¹‖ ≤ 1 := by
  by_cases h : j = k
  · simp [h]
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  simp only [rowNode, add_sub_add_right_eq_sub]
  rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun e => h (Fin.ext e)) with e | e
  · rw [← norm_neg, neg_sub, ← Nat.cast_sub e.le, Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ k.val - j.val by omega)
  · rw [← Nat.cast_sub e.le, Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ j.val - k.val by omega)

private theorem node_product {s T : ℕ} (ht : s ≤ T) (j : Fin s) (S : Finset (Fin s)) :
    ∀ n : ℕ, ‖(∏ k ∈ S, (X - C (rowNode ℂ k)) *
      C ((rowNode ℂ j - rowNode ℂ k)⁻¹)).coeff n‖ ≤ ((T : ℝ) + 1) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split <;> simp
  | @insert k S hk ih =>
    intro n
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, pow_succ]
    let P : ℂ[X] := ∏ r ∈ S, (X - C (rowNode ℂ r)) * C ((rowNode ℂ j - rowNode ℂ r)⁻¹)
    have hX : ‖(X * P).coeff n‖ ≤ ((T : ℝ) + 1) ^ S.card := by
      cases n with
      | zero => simp <;> positivity
      | succ n => rw [coeff_X_mul]; exact ih n
    rw [mul_comm (X - C _), mul_assoc, coeff_C_mul, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (node_diff_inv j k)).trans ?_
    change ‖((X - C (rowNode ℂ k)) * P).coeff n‖ ≤ _
    rw [sub_mul, coeff_sub, coeff_C_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add hX (mul_le_mul (node_size ht k) (ih n) (norm_nonneg _)
      (Nat.cast_nonneg T))).trans (by ring_nf <;> exact le_rfl)

theorem group_arch_bounds {G L : Type*} (t : G → ℕ) (T c : ℕ) (ht : ∀ g, t g ≤ T)
    (bad : ∀ g, L → Finset (Fin (t g))) (hc : ∀ g l, (bad g l).card ≤ c) :
    (∀ g i h, ‖rowVandermonde (rowNode (s := t g) ℂ) c i h‖ ≤ ((T : ℝ) + 1)^c) ∧
    (∀ g l h j, ‖rowLagrange (rowNode ℂ) (bad g l) c h j‖ ≤ ((T : ℝ) + 1)^c) := by
  have hone : 1 ≤ (T : ℝ) + 1 := by simp
  constructor
  · intro g i h
    rw [rowVandermonde, Matrix.of_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((node_size (ht g) i).trans
      (le_add_of_nonneg_right zero_le_one)) h.val).trans (pow_le_pow_right₀ hone h.isLt.le)
  · intro g l h j
    by_cases hj : j ∈ bad g l
    · simp only [rowLagrange, Matrix.of_apply, ite_eq_left hj, rowBasis]
      exact (node_product (ht g) j ((bad g l).erase j) h.val).trans
        (pow_le_pow_right₀ hone (Finset.card_erase_le.trans (hc g l)))
    · simp only [rowLagrange, Matrix.of_apply, ite_eq_right hj, norm_zero]
      positivity

end Q484.Local


