import Mathlib

namespace Q484.Curve
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (F K D : Type) [Field F] [CharZero F] [Field K] [Algebra ℚ K]
    [DivisionRing D] [Algebra K D] [Algebra ℚ D] [IsScalarTower ℚ K D]
    (σ : K →ₐ[ℚ] F)

def divisionTensorMap :
    letI := σ.toAlgebra
    F ⊗[ℚ] D →ₐ[F] F ⊗[K] D := by
  letI := σ.toAlgebra
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let j : D →ₐ[ℚ] F ⊗[K] D :=
    (Algebra.TensorProduct.includeRight : D →ₐ[K] F ⊗[K] D).restrictScalars ℚ
  exact Algebra.TensorProduct.lift (Algebra.ofId F (F ⊗[K] D)) j
    (fun a b => Algebra.commutes a (j b))

theorem divisionTensorMap_tmul (x : F) (d : D) :
    letI := σ.toAlgebra
    divisionTensorMap F K D σ (x ⊗ₜ[ℚ] d) = x ⊗ₜ[K] d := by
  letI := σ.toAlgebra
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let j : D →ₐ[ℚ] F ⊗[K] D :=
    (Algebra.TensorProduct.includeRight : D →ₐ[K] F ⊗[K] D).restrictScalars ℚ
  refine (Algebra.TensorProduct.lift_tmul (Algebra.ofId F (F ⊗[K] D)) j
    (fun a b => Algebra.commutes a (j b)) x d).trans ?_
  change (x ⊗ₜ[K] (1 : D)) * ((1 : F) ⊗ₜ[K] d) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

end
end Q484.Curve
