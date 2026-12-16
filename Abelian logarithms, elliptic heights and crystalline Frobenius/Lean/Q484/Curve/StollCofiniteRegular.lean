import Q484.Curve.StollAffineFraction
import Q484.Curve.StollAffineRegular
import Q484.Curve.StollSectionUnit
import Q484.Curve.StollDerivationBound

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k)))
    [IsProper C.hom] [IsIntegral C.left] [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
local notation "F" => C.left.functionField

theorem stollCofiniteRegular (hxC : topologicalKrullDim C.left ≤ 1)
    (U : C.left.Opens) [Nonempty U] (hU : IsAffineOpen U) (δ : Derivation k F F) :
    {x : (fieldSource k ⟶ C) | ¬ ∀ r : stollStalk C x, ∃ y : stollStalk C x,
      δ (algebraMap (stollStalk C x) F r) = algebraMap (stollStalk C x) F y}.Finite := by
  obtain ⟨z,hz⟩ := stoll_open_point C (U := U)
    (show (U : Set C.left).Nonempty from ⟨_,(Classical.choice (inferInstance : Nonempty U)).property⟩)
  letI : Algebra Γ(C.left,U) F := (C.left.germToFunctionField U).hom.toAlgebra
  letI : IsDomain Γ(C.left,U) := Function.Injective.isDomain
    (C.left.germToFunctionField U).hom (C.left.germToFunctionField_injective U)
  letI : IsFractionRing Γ(C.left,U) F := stollAffineFraction C.left U hU
  letI : IsScalarTower k Γ(C.left,U) F := stollAffineTower C U z hz
  letI : Algebra.FiniteType k Γ(C.left,U) := curve_section_finite U hU
  obtain ⟨d,hd,bound⟩ := stollDerivationBound Γ(C.left,U) δ
  apply (stoll_section_unit C hxC U d hd).subset
  rintro x hx ⟨hu,hunit⟩
  exact hx (stollAffineRegular C U hU δ d bound x hu hunit)

end Q484.Curve
