import Mathlib
namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

def stackedMatrixExtension (n : ℕ) :
    (L ⊗[F] Matrix (Fin n) (Fin n) F) ≃ₐ[L] Matrix (Fin n) (Fin n) L := by
  refine AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) F L).symm.toRingEquiv) ?_
  intro x
  change (matrixEquivTensor (Fin n) F L).symm (x ⊗ₜ[F] (1 : Matrix (Fin n) (Fin n) F)) = _
  rw [matrixEquivTensor_apply_symm]
  simp [Algebra.algebraMap_eq_smul_one]

variable [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]
    (D : Type*) [DivisionRing D] [Algebra ℚ D]

def stackedScalarExtension :
    (L ⊗[ℚ] D) ≃ₐ[L] (L ⊗[F] (F ⊗[ℚ] D)) :=
  AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F L L D).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

variable {F D} {σ : Type*} [Fintype σ] {n : ℕ}
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))

def stackedExtendWedderburn :
    (L ⊗[ℚ] D) ≃ₐ[L] (σ → Matrix (Fin n) (Fin n) L) :=
  (stackedScalarExtension F L D).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) W).trans
      ((Algebra.TensorProduct.piRight F L L (fun _ : σ => Matrix (Fin n) (Fin n) F)).trans
        (AlgEquiv.piCongrRight fun _ => stackedMatrixExtension F L n)))

theorem stackedExtendWedderburn_one (r : D) (s : σ) :
    stackedExtendWedderburn L W ((1 : L) ⊗ₜ[ℚ] r) s =
      (W ((1 : F) ⊗ₜ[ℚ] r) s).map (algebraMap F L) := by
  change (matrixEquivTensor (Fin n) F L).symm
    ((1 : L) ⊗ₜ[F] W ((1 : F) ⊗ₜ[ℚ] r) s) = _
  rw [matrixEquivTensor_apply_symm, one_smul]

end
end Q484.Curve
