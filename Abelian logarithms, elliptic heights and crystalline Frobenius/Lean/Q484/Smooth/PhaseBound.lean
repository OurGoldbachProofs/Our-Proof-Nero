import Q484.Smooth.PhaseAction

namespace Q484.Smooth
open Q484.Compression MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem phaseLinearPower_bound (v : σ → ℂ) {B : ℝ}
    (hb : ∀ i, ‖v i‖ ≤ B) (k : ℕ) (d : σ →₀ ℕ) :
    ‖((phaseLinear v)^k).coeff d‖ ≤ (1 + Fintype.card σ * max 0 B)^k := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero, coeff_one, pow_zero]
    split <;> simp
  | succ k ih =>
    rw [pow_succ', phaseLinear, Finset.sum_mul, coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : σ, max 0 B * (1 + Fintype.card σ * max 0 B)^k := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_assoc, coeff_C_mul, norm_mul, coeff_X_mul']
        apply mul_le_mul ((hb i).trans (le_max_right _ _)) _ (norm_nonneg _) (le_max_left _ _)
        split
        · exact ih _
        · rw [norm_zero]; positivity
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, pow_succ']
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem phaseCoupling_bound (v : σ → ℂ) {B : ℝ}
    (hb : ∀ i, ‖v i‖ ≤ B) (L : ℕ) (d : σ →₀ ℕ) :
    ‖(phaseCoupling L expWeight (phaseLinear v)).coeff d‖ ≤
      L * (1 + Fintype.card σ * max 0 B)^L := by
  rw [phaseCoupling, coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range L, (1 + Fintype.card σ * max 0 B)^L := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [coeff_C_mul, norm_mul, expWeight, norm_inv, Complex.norm_natCast]
      have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hfac)).trans ?_
      exact (phaseLinearPower_bound v hb k d).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Finset.mem_range.mp hk).le)
    _ = _ := by simp

theorem phaseAction_bound (full : Finset σ) (m J : ℕ) (q : ℂ × (σ → ℂ))
    {A B : ℝ} (ha : ‖Complex.exp q.1‖ ≤ A) (hb : ∀ i, ‖q.2 i‖ ≤ B)
    (i j : RetainedBox full m J) :
    let L := J + full.card * (m-1)
    ‖phaseAction full m J q i j‖ ≤ A * ((L : ℝ) * (1 + Fintype.card σ * max 0 B)^L) := by
  intro L
  rw [phaseAction, Matrix.smul_apply, smul_eq_mul, norm_mul]
  refine mul_le_mul ha ?_ (norm_nonneg _) ((norm_nonneg _).trans ha)
  change ‖(phaseCoupling L expWeight (phaseLinear q.2) *
    monomial j.val.val (1 : ℂ)).coeff i.val.val‖ ≤ _
  rw [coeff_mul_monomial']
  split
  · simpa using phaseCoupling_bound q.2 hb L (i.val.val - j.val.val)
  · rw [norm_zero]; positivity

end Q484.Smooth
