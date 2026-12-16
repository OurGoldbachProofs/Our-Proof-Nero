import Mathlib

namespace Q484.Crystal

variable {K ι : Type*} [Field K]

-- Quaternion theorem, lines 3349–3359. The geometric realization supplies
-- the spanning hypothesis after extension of scalars.
theorem quaternion_commutant_scalar
    (A : ι → Matrix (Fin 2) (Fin 2) K)
    (hA : Submodule.span K (Set.range A) = ⊤)
    (X : Matrix (Fin 2) (Fin 2) K)
    (hX : ∀ i, X * A i = A i * X) :
    ∃ c : K, X = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hall (M : Matrix (Fin 2) (Fin 2) K) : X * M = M * X := by
    have hm : M ∈ Submodule.span K (Set.range A) := by rw [hA]; trivial
    induction hm using Submodule.span_induction with
    | mem m h => obtain ⟨i, rfl⟩ := h; exact hX i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]
  have h01 := hall !![0, 1; 0, 0]
  have h10 := hall !![0, 0; 1, 0]
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h01
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h10
  have h₃ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h01
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂ h₃
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h₁.symm, h₂, h₃]

theorem quaternion_intertwiner_scalar
    (A B : ι → Matrix (Fin 2) (Fin 2) K)
    (hA : Submodule.span K (Set.range A) = ⊤)
    (X Y : Matrix (Fin 2) (Fin 2) K) (hY : IsUnit Y.det)
    (hx : ∀ i, X * A i = B i * X) (hy : ∀ i, Y * A i = B i * Y) :
    ∃ c : K, X = c • Y := by
  have h (i : ι) : (Y⁻¹ * X) * A i = A i * (Y⁻¹ * X) := by
    have hinv : Y⁻¹ * B i = A i * Y⁻¹ := by
      calc
        Y⁻¹ * B i = (Y⁻¹ * B i) * (Y * Y⁻¹) := by
          rw [Matrix.mul_nonsing_inv Y hY, mul_one]
        _ = (Y⁻¹ * (B i * Y)) * Y⁻¹ := by simp only [mul_assoc]
        _ = A i * Y⁻¹ := by
          rw [← hy i, ← mul_assoc, Matrix.nonsing_inv_mul Y hY, one_mul]
    rw [mul_assoc, hx i, ← mul_assoc, hinv, mul_assoc]
  obtain ⟨c, hc⟩ := quaternion_commutant_scalar A hA (Y⁻¹ * X) h
  refine ⟨c, ?_⟩
  calc
    X = Y * (Y⁻¹ * X) := by rw [← mul_assoc, Matrix.mul_nonsing_inv Y hY, one_mul]
    _ = c • Y := by rw [hc, mul_smul_comm, mul_one]

theorem quaternion_intertwiner_sign
    (A B : ι → Matrix (Fin 2) (Fin 2) K)
    (hA : Submodule.span K (Set.range A) = ⊤)
    (X Y : Matrix (Fin 2) (Fin 2) K) (dX : X.det = 1) (dY : Y.det = 1)
    (hx : ∀ i, X * A i = B i * X) (hy : ∀ i, Y * A i = B i * Y) :
    X = Y ∨ X = -Y := by
  obtain ⟨c, hc⟩ := quaternion_intertwiner_scalar A B hA X Y (by rw [dY]; exact isUnit_one) hx hy
  rw [hc, Matrix.det_smul, dY, mul_one, Fintype.card_fin] at dX
  rcases sq_eq_one_iff.mp dX with h | h <;> simp [hc, h]

end Q484.Crystal
