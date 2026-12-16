import Mathlib

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme} (π : X ⟶ Y) (U : Y.Opens)

theorem finiteAffine [IsFinite π] (hU : IsAffineOpen U) :
    IsAffineOpen (π ⁻¹ᵁ U) ∧ (π.app U).hom.Finite :=
  ⟨hU.preimage π, π.finite_app U hU⟩

theorem preimageNonempty [IsDominant π] [Nonempty U] : Nonempty (π ⁻¹ᵁ U) := by
  obtain ⟨y⟩ := ‹Nonempty U›
  obtain ⟨x, hx⟩ := π.denseRange.exists_mem_open U.isOpen ⟨y.val, y.property⟩
  exact ⟨⟨x, hx⟩⟩

theorem finiteInjective [IsFinite π] [IsDominant π] [IsIntegral Y] :
    Function.Injective (π.app U).hom := by
  have := IsSchemeTheoreticallyDominant.of_isDominant π
  exact π.app_injective U

variable [IsFinite π] [IsDominant π] [IsIntegral X] [IsIntegral Y] [Nonempty U]

theorem finiteFractions (hU : IsAffineOpen U) :
    letI := preimageNonempty π U
    IsFractionRing Γ(Y, U) Y.functionField ∧
      IsFractionRing Γ(X, π ⁻¹ᵁ U) X.functionField := by
  letI := preimageNonempty π U
  exact ⟨functionField_isFractionRing_of_isAffineOpen Y U hU,
    functionField_isFractionRing_of_isAffineOpen X _ (hU.preimage π)⟩

def finiteFieldMap (hU : IsAffineOpen U) : Y.functionField →+* X.functionField := by
  letI := preimageNonempty π U
  have hf := (finiteFractions π U hU).1
  exact IsFractionRing.lift (g := (algebraMap Γ(X, π ⁻¹ᵁ U) X.functionField).comp (π.app U).hom)
    ((X.germToFunctionField_injective _).comp (finiteInjective π U))

theorem finiteFieldMap_app (hU : IsAffineOpen U) (x : Γ(Y, U)) :
    letI := preimageNonempty π U
    finiteFieldMap π U hU (algebraMap Γ(Y, U) Y.functionField x) =
      algebraMap Γ(X, π ⁻¹ᵁ U) X.functionField ((π.app U).hom x) := by
  letI := preimageNonempty π U
  have hf := (finiteFractions π U hU).1
  unfold finiteFieldMap
  exact IsFractionRing.lift_algebraMap _ _

theorem finiteTower (hU : IsAffineOpen U) :
    letI := preimageNonempty π U
    letI := (π.app U).hom.toAlgebra
    letI := ((algebraMap Γ(X, π ⁻¹ᵁ U) X.functionField).comp (π.app U).hom).toAlgebra
    letI := (finiteFieldMap π U hU).toAlgebra
    IsScalarTower Γ(Y, U) Γ(X, π ⁻¹ᵁ U) X.functionField ∧
    IsScalarTower Γ(Y, U) Y.functionField X.functionField ∧
    FiniteDimensional Y.functionField X.functionField := by
  letI := preimageNonempty π U
  letI := (π.app U).hom.toAlgebra
  letI := ((algebraMap Γ(X, π ⁻¹ᵁ U) X.functionField).comp (π.app U).hom).toAlgebra
  letI := (finiteFieldMap π U hU).toAlgebra
  have h₁ : IsScalarTower Γ(Y, U) Γ(X, π ⁻¹ᵁ U) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₂ : IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => (finiteFieldMap_app π U hU x).symm
  have h₃ : Module.Finite Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := π.finite_app U hU
  have h₄ : FaithfulSMul Γ(Y, U) Γ(X, π ⁻¹ᵁ U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (finiteInjective π U)
  obtain ⟨_, _⟩ := finiteFractions π U hU
  exact ⟨h₁, h₂, Module.Finite.of_isLocalization Γ(Y, U) Γ(X, π ⁻¹ᵁ U) Γ(Y, U)⁰⟩

end
end Q484.Projection
