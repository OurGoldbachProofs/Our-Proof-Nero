import Q484.Compression.Vand

namespace Q484.Compression

private theorem minor_det_bound {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Nat.factorial n : ℝ) * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (n + 1), B * ((Nat.factorial n : ℝ) * B ^ n) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact mul_le_mul (hA 0 j)
          (ih (A.submatrix Fin.succ j.succAbove) (fun i k => hA i.succ (j.succAbove k)))
          (norm_nonneg _) hB
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring

variable {m : ℕ} {nodes : Fin m → ℂ} {R δ : ℝ}

theorem taylorVandermonde_norm_le (hR : 1 ≤ R) (hs : ∀ i, ‖nodes i‖ ≤ R)
    (i j : Fin m) : ‖taylorVandermonde nodes i j‖ ≤ R ^ m := by
  rw [taylorVandermonde_apply, norm_div, norm_pow, Complex.norm_natCast]
  have hf : (1 : ℝ) ≤ (Nat.factorial i.val : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.factorial i.val from Nat.factorial_pos i.val)
  exact (div_le_self (by positivity) hf).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (hs j) i.val).trans
      (pow_le_pow_right₀ hR i.isLt.le))

/-- The pair factors are retained individually, so no rounding is needed
for blocks of order zero or one. -/
noncomputable def taylorDetLower (m : ℕ) (δ : ℝ) : ℝ :=
  (∏ i : Fin m, (Nat.factorial i.val : ℝ)⁻¹) *
    ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, δ

theorem taylorDetLower_pos (m : ℕ) (hd : 0 < δ) : 0 < taylorDetLower m δ := by
  unfold taylorDetLower
  refine mul_pos (Finset.prod_pos fun i _ => inv_pos.mpr ?_)
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hd)
  exact_mod_cast Nat.factorial_pos i.val

theorem taylorVandermonde_det_lower (hd : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖nodes j - nodes i‖) :
    taylorDetLower m δ ≤ ‖(taylorVandermonde nodes).det‖ := by
  rw [taylorVandermonde_det, norm_mul]
  simp only [norm_prod, norm_inv, Complex.norm_natCast, taylorDetLower]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hd.le) ?_
  intro i _
  exact Finset.prod_le_prod₀ (fun _ _ => hd.le)
    (fun j hj => hsep i j (Finset.mem_Ioi.mp hj).ne)

/-- Cramer's estimate for the inverse Taylor block in Section 2. -/
theorem taylorVandermonde_inv_norm_le (hR : 1 ≤ R) (hs : ∀ i, ‖nodes i‖ ≤ R)
    (hd : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ ‖nodes j - nodes i‖)
    (i j : Fin m) :
    ‖(taylorVandermonde nodes)⁻¹ i j‖ ≤ (taylorDetLower m δ)⁻¹ *
      ((Nat.factorial (m - 1) : ℝ) * (R ^ m) ^ (m - 1)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      norm_mul, norm_inv, Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hinv := one_div_le_one_div_of_le (taylorDetLower_pos _ hd)
      (taylorVandermonde_det_lower hd hsep)
    simp only [one_div] at hinv
    exact mul_le_mul hinv
      (minor_det_bound (pow_nonneg hR0 (n + 1))
        ((taylorVandermonde nodes).submatrix j.succAbove i.succAbove)
        (fun a b => taylorVandermonde_norm_le hR hs (j.succAbove a) (i.succAbove b)))
      (norm_nonneg _) (inv_nonneg.mpr (taylorDetLower_pos _ hd).le)

end Q484.Compression
