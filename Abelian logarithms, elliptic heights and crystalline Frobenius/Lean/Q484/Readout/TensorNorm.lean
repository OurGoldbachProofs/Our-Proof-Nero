import Q484.Readout.TensorShear

namespace Q484.Readout

open Matrix

theorem norm_tensorAction_le {σ : Type} [Fintype σ] (k : ℕ) (A : Matrix σ σ ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hA : ∀ x y, ‖A x y‖ ≤ R) :
    ‖tensorAction k A‖ ≤ (Fintype.card σ : ℝ) ^ k * R ^ k := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro x
  change ‖∑ y : Fin k → σ, (∏ i, A (x i) (y i)) * v y‖ ≤ _
  calc
    _ ≤ ∑ y : Fin k → σ, ‖(∏ i, A (x i) (y i)) * v y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _y : Fin k → σ, R ^ k * ‖v‖ := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul, norm_prod]
      apply mul_le_mul _ (norm_le_pi_norm v y) (norm_nonneg _) (pow_nonneg hR _)
      have h := Finset.prod_le_prod₀
        (s := Finset.univ) (f := fun i => ‖A (x i) (y i)‖) (g := fun _ => R)
        (fun i _ => norm_nonneg _) (fun i _ => hA _ _)
      simpa using h
    _ = _ := by
      simp [mul_assoc]

theorem norm_tensorShear_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (u : ι → ℂ) :
    ‖tensorShear k u‖ ≤ (Fintype.card (Unit ⊕ ι ⊕ (ι × ι)) : ℝ) ^ k * (1 + ‖u‖) ^ k := by
  apply norm_tensorAction_le k _ _ (by positivity)
  intro x y
  rw [LinearMap.toMatrix'_apply]
  have h (j : Unit ⊕ ι ⊕ (ι × ι)) : ‖(Pi.single y 1 : Unit ⊕ ι ⊕ (ι × ι) → ℂ) j‖ ≤ 1 := by
    rw [Pi.single_apply]
    split <;> simp
  rcases x with (_ | i | ij)
  · exact (h (.inl ())).trans (le_add_of_nonneg_right (norm_nonneg _))
  · change ‖(Pi.single y 1 : Unit ⊕ ι ⊕ (ι × ι) → ℂ) (.inr (.inl i)) + (Pi.single y 1 : Unit ⊕ ι ⊕ (ι × ι) → ℂ) (.inl ()) * u i‖ ≤ _
    apply (norm_add_le _ _).trans
    apply add_le_add (h _)
    rw [norm_mul]
    exact (mul_le_mul (h _) (norm_le_pi_norm u i) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · exact (h (.inr (.inr ij))).trans (le_add_of_nonneg_right (norm_nonneg _))

end Q484.Readout

