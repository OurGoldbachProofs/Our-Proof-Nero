import Mathlib

namespace Q484.Crystal

open Matrix

variable {K : Type*} [Field K]

private def cyclicFrame (A : Matrix (Fin 2) (Fin 2) K) (x y : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]

private theorem cyclicFrame_exists (A : Matrix (Fin 2) (Fin 2) K)
    (hsep : A.trace ^ 2 ≠ 4 * A.det) :
    ∃ x y : K, (cyclicFrame A x y).det ≠ 0 := by
  by_contra! h
  have h₁ := h 1 0
  have h₂ := h 0 1
  simp [cyclicFrame, Matrix.det_fin_two] at h₁ h₂
  have h₃ : A 1 1 = A 0 0 := by
    apply sub_eq_zero.mp
    simpa [cyclicFrame, Matrix.det_fin_two, h₁, h₂] using h 1 1
  apply hsep
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, h₁, h₂, h₃]
  ring

private theorem cyclicFrame_mul (A : Matrix (Fin 2) (Fin 2) K) (x y : K) :
    A * cyclicFrame A x y =
      cyclicFrame A x y * !![0, -A.det; 1, A.trace] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two,
      cyclicFrame] <;> ring

private theorem normalizedFrame [IsAlgClosed K] (A : Matrix (Fin 2) (Fin 2) K)
    (hsep : A.trace ^ 2 ≠ 4 * A.det) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det = 1 ∧
      A * P = P * !![0, -A.det; 1, A.trace] := by
  obtain ⟨x, y, hxy⟩ := cyclicFrame_exists A hsep
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (cyclicFrame A x y).det⁻¹
    (show 0 < (2 : ℕ) by decide)
  refine ⟨c • cyclicFrame A x y, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hxy]
  · rw [Matrix.mul_smul, Matrix.smul_mul, cyclicFrame_mul]

/-- The orbit assertion in the proof of frobenius-independence, lines 3205–3209.
The discriminant condition expresses separability of the characteristic polynomial. -/
theorem sl2_conjugacy [IsAlgClosed K] (A B : Matrix (Fin 2) (Fin 2) K)
    (ht : A.trace = B.trace) (hd : A.det = B.det)
    (hsep : A.trace ^ 2 ≠ 4 * A.det) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, P.det = 1 ∧ P * A * P⁻¹ = B := by
  obtain ⟨U, hu, hA⟩ := normalizedFrame A hsep
  rw [ht, hd] at hsep hA
  obtain ⟨V, hv, hB⟩ := normalizedFrame B hsep
  have iU : IsUnit U.det := by rw [hu]; exact isUnit_one
  have hP : (V * U⁻¹).det = 1 := by rw [Matrix.det_mul, Matrix.det_nonsing_inv, hu, hv]; simp
  refine ⟨V * U⁻¹, hP, ?_⟩
  have iP : IsUnit (V * U⁻¹).det := by rw [hP]; exact isUnit_one
  have h : V * U⁻¹ * A = B * (V * U⁻¹) := by
    calc
      _ = V * U⁻¹ * (A * U) * U⁻¹ := by
        rw [← mul_assoc, mul_assoc (V * U⁻¹ * A), Matrix.mul_nonsing_inv U iU, mul_one]
      _ = _ := by
        rw [hA, ← mul_assoc, mul_assoc V U⁻¹ U, Matrix.nonsing_inv_mul U iU,
          mul_one, ← hB, mul_assoc]
  rw [h, mul_assoc, Matrix.mul_nonsing_inv _ iP, mul_one]

end Q484.Crystal
