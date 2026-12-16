import Q484.Spread.UniversalReflect
import Q484.TangentBase.Group

namespace Q484.Curve
open Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

local notation "Ω" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false in
theorem weilMonHom (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety)
    (hf : IsMonHom ((Over.pullback (fieldSpecMap ℚ Ω)).map f)) :
    IsMonHom f :=
  (Q484.Spread.baseChange_monHom_iff Ω f).mp hf

#print axioms weilMonHom
end Q484.Curve
