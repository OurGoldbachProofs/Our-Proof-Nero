import Mathlib

namespace Q484.Perimeter

variable {d E : ℕ}

private theorem det_scale (hd : d = 2 ^ E) :
    (d : ℝ) * (1 / (2 : ℝ) ^ (4 * E)) = 1 / (2 : ℝ) ^ (3 * E) := by
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, show 4 * E = E + 3 * E by omega, pow_add]
  field_simp

/-- The squared Euclidean estimate at the induction precision. -/
theorem det_upper_norm (hd : d = 2 ^ E) (L : Matrix (Fin d) (Fin d) ℝ)
    (hl : ∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) (v : Fin d → ℝ) :
    ∑ i, (L.mulVec v i)^2 ≤ (1 / (2 : ℝ) ^ (3 * E))^2 * ∑ i, (v i)^2 := by
  have row (i : Fin d) :
      (L.mulVec v i)^2 ≤ (d : ℝ) * (1 / (2 : ℝ) ^ (4 * E))^2 * ∑ j, (v j)^2 := by
    have hr : ∑ j, (L i j)^2 ≤ (d : ℝ) * (1 / (2 : ℝ) ^ (4 * E))^2 := by
      simpa only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hl i j) 2)
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (L i) v).trans
      (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun j _ => sq_nonneg _))
  refine (Finset.sum_le_sum (fun i _ => row i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← det_scale hd]
  ring

/-- Extend the unsigned Leibniz sum to all maps of the column set. -/
private theorem det_column_bound (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.det‖ ≤ ∏ i, ∑ j, ‖A j i‖ := by
  classical
  let f : Equiv.Perm (Fin d) → (Fin d → Fin d) := fun σ i => σ i
  have hf : Function.Injective f := by
    intro σ τ h
    exact Equiv.ext fun i => congrFun h i
  rw [Matrix.det_apply', Fintype.prod_sum (fun i j => ‖A j i‖)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm (Fin d), ∏ i, ‖A (σ i) i‖ := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, norm_prod]
    _ = ∑ g ∈ Finset.univ.image f, ∏ i, ‖A (g i) i‖ := by
      rw [Finset.sum_image hf.injOn] <;> rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The identity minus the small error is invertible. The determinant
upper bound retains the full factor at each of the d columns. -/
theorem det_upper (hd : d = 2 ^ E) (he : 0 < E) (L : Matrix (Fin d) (Fin d) ℝ)
    (hl : ∀ i j, |L i j| ≤ 1 / (2 : ℝ) ^ (4 * E)) :
    (1 - L).det ≠ 0 ∧ |(1 - L).det| ≤ (1 + 1 / (2 : ℝ) ^ (3 * E)) ^ d := by
  constructor
  · intro hz
    obtain ⟨v,hv,hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have hp : 0 < ∑ j, (v j)^2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (show v i ≠ 0 from hi))
        (Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have ht : 1 / (2 : ℝ) ^ (3 * E) < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact one_lt_pow₀ (by norm_num) (by omega)
    have hsq : (1 / (2 : ℝ) ^ (3 * E))^2 < 1 := by
      simpa using pow_lt_pow_left₀ ht (by positivity) (by decide : (2 : ℕ) ≠ 0)
    have hb := det_upper_norm hd L hl v
    rw [← hzv] at hb
    exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left hp hsq)
  · rw [← Real.norm_eq_abs]
    refine (det_column_bound (1 - L)).trans ?_
    have hc (i : Fin d) :
        ∑ j, ‖(1 - L) j i‖ ≤ 1 + 1 / (2 : ℝ) ^ (3 * E) := by
      calc
        _ ≤ ∑ j : Fin d, ((if j = i then (1 : ℝ) else 0) + 1 / (2 : ℝ) ^ (4 * E)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [Matrix.sub_apply, Matrix.one_apply]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · split <;> simp
          · simpa only [Real.norm_eq_abs] using hl j i
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, det_scale hd]
          simp
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg ((1 - L) j i))
        (fun i _ => hc i))

end Q484.Perimeter

