import Q484.PositiveSection.ZeroWordSum

namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.AddChange MvPolynomial NumberField
open scoped Classical
variable {I F U : Type} [Field F] {l : ℕ}
    (P : ∀ n : ℕ, (Fin n → Fin l) → U → MvPolynomial I F)

theorem zeroWordSumArch (K : ℕ) (H : ℝ)
    (harch : ∀ (v : F →+* ℂ) n, n ≤ K → ∀ b u j, ‖v ((P n b u).coeff j)‖ ≤ Real.exp H)
    (v : F →+* ℂ) (u : U) (k : ↥(discIndices l K)) (j : I →₀ ℕ) :
    ‖v ((zeroWordSum P u k.val).coeff j)‖ ≤
      Real.exp (H + Real.log (K.factorial : ℝ) + Real.log (((l:ℝ)+1)^K)) := by
    have h1 : 1 ≤ ((l:ℝ)+1)^K := one_le_pow₀ (by simp)
    refine le_trans (b := Real.exp (H + Real.log (((l:ℝ)+1)^K))) ?_
      (Real.exp_le_exp.mpr (add_le_add (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos K))) le_rfl))
    have hk := (mem_discIndices _ _ _).mp k.property
    rw [zeroWordSum_coeff, wordCoefficient, map_sum, Real.exp_add,
      Real.exp_log (zero_lt_one.trans_le h1), mul_comm (Real.exp _)]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _b : Fin (∑ i, k.val i) → Fin l, Real.exp H) ?_ ?_
    · apply Finset.sum_le_sum
      intro b _
      split
      · rw [map_mul, norm_mul, map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (harch v _ hk b u j)
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
      · rw [map_zero,norm_zero]; positivity
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg l) (le_add_of_nonneg_right zero_le_one) _).trans
          (pow_le_pow_right₀ (by simp) hk)) (Real.exp_pos _).le

end Q484.PositiveSection
