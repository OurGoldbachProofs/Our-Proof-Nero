import Q484.Curve.StollHomRank
import Q484.Curve.FieldEndAction

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule

theorem stollEndExtend {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (P : AbelianVariety k) [Module.Finite ℤ (fieldEndRing P k)] :
    FiniteDimensional ℚ (stollHomSpace P P) := by
  let act : TensorProduct ℤ ℚ (fieldEndRing P k) →ₗ[ℚ]
      (P.points → TensorProduct ℤ ℚ P.points) :=
    { toFun := fun u x => endTensorAction (fieldEndRing P k) P.points u (rationalTensor P.points x)
      map_add' := by
        intro u v
        funext x
        rw [map_add] <;> rfl
      map_smul' := by
        intro a u
        funext x
        rw [map_smul] <;> rfl }
  have h : stollHomSpace P P ≤ LinearMap.range act := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨rationalTensor _ (fieldEnd P k f), ?_⟩
    funext x
    exact (fieldEndActs P k f x).symm
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end Q484.Curve

