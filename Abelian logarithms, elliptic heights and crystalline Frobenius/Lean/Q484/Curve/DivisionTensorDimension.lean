import Mathlib

namespace Q484.Curve
open Module
open scoped TensorProduct Classical
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]

noncomputable abbrev splitFiber (D : Type) [DivisionRing D] [Algebra K D]
    (σ : K →ₐ[ℚ] F) := letI := σ.toAlgebra; F ⊗[K] D

theorem divisionTensorDimension (K F D : Type) [Field K] [CharZero K]
    [Field F] [CharZero F] [IsAlgClosed F] [DivisionRing D] [Algebra ℚ D]
    [Algebra K D] [IsScalarTower ℚ K D] [FiniteDimensional ℚ K] [FiniteDimensional K D] :
    finrank F (F ⊗[ℚ] D) = finrank F (∀ σ : K →ₐ[ℚ] F, splitFiber D σ) := by
  letI : FiniteDimensional ℚ D := Module.Finite.trans K D
  have h (σ : K →ₐ[ℚ] F) : finrank F (splitFiber D σ) = finrank K D := by
    letI := σ.toAlgebra
    exact Module.finrank_baseChange
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype]
  simp only [h, Finset.sum_const, Finset.card_univ, AlgHom.card, smul_eq_mul,
    Module.finrank_mul_finrank]

end Q484.Curve
