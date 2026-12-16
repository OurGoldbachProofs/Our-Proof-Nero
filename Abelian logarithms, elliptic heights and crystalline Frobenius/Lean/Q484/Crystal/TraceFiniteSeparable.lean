import Q484.Crystal.TraceFiberDegree
import Q484.Crystal.TraceGenericFraction

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

theorem trace_finite_of_integral_pair {L M U : Type*} [Field L] [Field M] [Field U]
    [Algebra L M] [Algebra L U] [Algebra M U] [IsScalarTower L M U]
    (x y : U) (hx : IsIntegral M x) (hy : IsIntegral M y)
    [IsFractionRing (Algebra.adjoin L ({x,y} : Set U)) U] :
    Module.Finite M U := by
  let E := IntermediateField.adjoin M ({x,y} : Set U)
  have : FiniteDimensional M E := IntermediateField.finiteDimensional_adjoin_pair
    hx hy
  have h : Algebra.adjoin L ({x,y} : Set U) ≤ (E.restrictScalars L).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin M _)
  apply Module.Finite.of_surjective E.val.toLinearMap
  intro z
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (Algebra.adjoin L ({x,y} : Set U)) z
  exact ⟨⟨a.val / b.val, E.div_mem (h a.property) (h b.property)⟩, he⟩

theorem trace_finite_of_separable_pair {L M U : Type*} [Field L] [Field M] [Field U]
    [Algebra L M] [Algebra L U] [Algebra M U] [IsScalarTower L M U]
    [Algebra.IsSeparable M U] (x y : U)
    [IsFractionRing (Algebra.adjoin L ({x,y} : Set U)) U] :
    Module.Finite M U := by
  exact trace_finite_of_integral_pair (L := L) x y
    (Algebra.IsSeparable.isIntegral M x) (Algebra.IsSeparable.isIntegral M y)

theorem trace_finite_of_separable {L M : Type*} [Field L] [Field M] [Algebra L M]
    (V : WeierstrassCurve.Affine L) (pull : M →ₐ[L] V.FunctionField)
    (sep : letI := pull.toRingHom.toAlgebra; Algebra.IsSeparable M V.FunctionField) :
    letI := pull.toRingHom.toAlgebra
    Module.Finite M V.FunctionField := by
  let : Algebra M V.FunctionField := pull.toRingHom.toAlgebra
  have : IsScalarTower L M V.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (pull.commutes a).symm
  have : Algebra.IsSeparable M V.FunctionField := sep
  have := trace_generic_fraction V
  exact trace_finite_of_separable_pair (L := L)
    (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X))
    (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))

theorem trace_finite_kernel_of_degree {L M Q : Type*} [Field L] [Field M] [Algebra L M]
    [AddGroup Q] [DecidableEq L] (V : WeierstrassCurve.Affine L)
    (φ : V.Point →+ Q) (pull : M →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra
              Algebra.IsSeparable M V.FunctionField ∧
                Field.finSepDegree M V.FunctionField = Nat.card φ.ker) :
    Finite φ.ker := by
  let : Algebra M V.FunctionField := pull.toRingHom.toAlgebra
  have : Algebra.IsSeparable M V.FunctionField := degree.1
  have : Module.Finite M V.FunctionField := trace_finite_of_separable V pull degree.1
  have hd : Field.finSepDegree M V.FunctionField = Nat.card φ.ker := degree.2
  rw [Field.finSepDegree_eq_finrank_of_isSeparable] at hd
  exact Nat.finite_of_card_ne_zero (hd ▸ Module.finrank_pos.ne' : Nat.card φ.ker ≠ 0)

end Q484.Crystal


