import Mathlib

namespace Q484.Crystal

theorem complex_minor_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, norm_prod] <;>
        simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (A (σ i) i)) (fun i _ => h (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

theorem complex_inverse_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (h : ∀ i j, ‖A i j‖ ≤ B) (hd : 1 ≤ ‖A.det‖) (i j : Fin n) :
    ‖A⁻¹ i j‖ ≤ (n-1).factorial * B ^ (n-1) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    norm_num [hz] at hd)
  have eq : A.det • A⁻¹ = A.adjugate := by
    calc
      _ = (A.det • (1 : Matrix (Fin n) (Fin n) ℂ)) * A⁻¹ := by
        rw [smul_mul_assoc, one_mul]
      _ = _ := by rw [← Matrix.adjugate_mul, mul_assoc, Matrix.mul_nonsing_inv A hu, mul_one]
  have e : A.det * A⁻¹ i j = A.adjugate i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) eq
  calc
    _ ≤ ‖A.det * A⁻¹ i j‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hd
    _ ≤ _ := by
      rw [e]
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
        simpa [norm_mul] using complex_minor_size (A.submatrix j.succAbove i.succAbove)
          B (fun a b => h _ _)

end Q484.Crystal
