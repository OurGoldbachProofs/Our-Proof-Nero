import Q484.Curve.StollRegularAtPrime
import Q484.Curve.StollDVR

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
    [Algebra k C.left.functionField]
local notation "F" => C.left.functionField

theorem stollAffineRegular (U : C.left.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (δ : Derivation k F F) (d : Γ(C.left,U))
    (bound : ∀ r : Γ(C.left,U), ∃ y : Γ(C.left,U),
      C.left.germToFunctionField U d * δ (C.left.germToFunctionField U r) =
        C.left.germToFunctionField U y)
    (x : fieldSource k ⟶ C) (hx : pointSupport C x ∈ U)
    (hd : IsUnit (C.left.presheaf.germ U (pointSupport C x) hx d)) :
    ∀ r : stollStalk C x, ∃ y : stollStalk C x,
      δ (algebraMap (stollStalk C x) F r) = algebraMap (stollStalk C x) F y := by
  let z : U := ⟨pointSupport C x,hx⟩
  letI : Algebra Γ(C.left,U) (stollStalk C x) :=
    TopCat.Presheaf.algebra_section_stalk C.left.presheaf z
  letI : Algebra Γ(C.left,U) F := (C.left.germToFunctionField U).hom.toAlgebra
  letI : IsScalarTower Γ(C.left,U) (stollStalk C x) F :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (C.left.algebraMap_germ_eq_germToFunctionField hx r).symm
  letI : IsLocalization.AtPrime (stollStalk C x) (hU.primeIdealOf z).asIdeal :=
    hU.isLocalization_stalk z
  exact stollRegularAtPrime Γ(C.left,U) (stollStalk C x) (hU.primeIdealOf z).asIdeal δ d hd bound

end Q484.Curve
