import Q484.Curve.StollAffineFraction
import Q484.Curve.CurveOpenDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Cardinal
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem fractionTrdeg (k R L : Type) [Field k] [CommRing R] [IsDomain R] [Field L]
    [Algebra k R] [Algebra k L] [Algebra R L] [IsFractionRing R L] [IsScalarTower k R L] :
    Algebra.trdeg k L = Algebra.trdeg k R := by
  letI : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  rw [← trdeg_add_eq k R (A := L),trdeg_eq_zero (R := R) (A := L),add_zero]

theorem stollFieldTrdeg {k : Type} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k)))
    [IsIntegral C.left] [LocallyOfFiniteType C.hom] [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1) (U : C.left.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    Algebra.trdeg k C.left.functionField ≤ 1 := by
  obtain ⟨z,hz,hc⟩ := dense_iff_inter_open.mp (dense_closedPoints_over_field C) U U.isOpen
    (show (U : Set C.left).Nonempty from ⟨_,(Classical.choice (inferInstance : Nonempty U)).property⟩)
  obtain ⟨x,rfl⟩ := exists_point_of_closed C z hc
  letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
  letI : IsDomain Γ(C.left,U) := Function.Injective.isDomain
    (C.left.germToFunctionField U).hom (C.left.germToFunctionField_injective U)
  letI : IsFractionRing Γ(C.left,U) C.left.functionField := stollAffineFraction C.left U hU
  letI : IsScalarTower k Γ(C.left,U) C.left.functionField := stollAffineTower C U x hz
  rw [fractionTrdeg k Γ(C.left,U) C.left.functionField,
    ← fractionTrdeg k Γ(C.left,U) (FractionRing Γ(C.left,U))]
  exact curve_open_dimension C hxC U hU

end Q484.Curve
