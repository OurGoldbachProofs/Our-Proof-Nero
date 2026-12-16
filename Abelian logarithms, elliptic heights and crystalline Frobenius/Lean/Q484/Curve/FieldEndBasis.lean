import Q484.Curve.FieldEndAction
import Q484.Rank.MordellWeil
import Q484.Rank.EndBridge
import Q484.Rank.PointBasis

namespace Q484.Curve
open Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower

variable {k : Type} [Field k] (B : AbelianVariety k)
  (F : Type) [Field F] [Algebra k F]
  {D : Type*} [DivisionRing D] [Algebra ℚ D]
  (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)

noncomputable abbrev fieldEndBasisModule : Module D (ℚ ⊗[ℤ] B.points) :=
  Module.compHom _ R.symm.toRingEquiv.toRingHom

theorem fieldEndBasisTower :
    letI := fieldEndBasisModule B F R
    IsScalarTower ℚ D (ℚ ⊗[ℤ] B.points) := by
  letI := fieldEndBasisModule B F R
  constructor
  intro r d v
  change R.symm (r • d) • v = r • (R.symm d • v)
  rw [map_smul, smul_assoc]

variable [Module.Finite ℤ B.points]

theorem fieldEndPointBasis [CharZero D] :
    letI := fieldEndBasisModule B F R
    ∃ m : ℕ, ∃ v : Fin m → B.points, ∃ P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points),
      ∀ i, rationalTensor B.points (v i) = P i := by
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  letI := mordellWeil_finiteDimensional B.points
  exact ⟨_,exists_point_basis B.points D⟩

theorem fieldEndBasis :
    ∃ m : ℕ, ∃ rat : (ℚ ⊗[ℤ] B.points) ≃ₗ[ℚ] (Fin m → D),
      ∀ (s : ℚ ⊗[ℤ] fieldEndRing B F) (v : ℚ ⊗[ℤ] B.points),
        rat (s • v) = R s • rat v := by
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  letI := mordellWeil_finiteDimensional B.points
  letI := Module.Finite.of_restrictScalars_finite ℚ D (ℚ ⊗[ℤ] B.points)
  let P := Module.finBasis D (ℚ ⊗[ℤ] B.points)
  refine ⟨_,P.equivFun.restrictScalars ℚ,?_⟩
  intro s v
  change P.equivFun (s • v) = R s • P.equivFun v
  rw [← map_smul]
  change P.equivFun (s • v) = P.equivFun (R.symm (R s) • v)
  rw [R.symm_apply_apply]

end Q484.Curve
