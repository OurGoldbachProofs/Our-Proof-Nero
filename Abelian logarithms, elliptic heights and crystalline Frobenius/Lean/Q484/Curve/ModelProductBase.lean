import Q484.Geometry.Abelian
import Q484.Geometry.BasePoints

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

noncomputable def modelProductBase {k : Type} [Field k] (F : Type) [Field F] [Algebra k F]
    {I : Type} (A : I → AbelianVariety k) (P : AbelianVariety k)
    (ρ : ∀ i, P.variety ⟶ (A i).variety)
    (h : IsLimit (Fan.mk (f := fun i => (A i).variety) P.variety ρ)) :
    IsLimit (Fan.mk (f := fun i => ambientBase (A i).variety F)
      (ambientBase P.variety F) (fun i => (Over.pullback (fieldSpecMap k F)).map (ρ i))) :=
  isLimitFanMkObjOfIsLimit (Over.pullback (fieldSpecMap k F))
    (fun i => (A i).variety) ρ h

end Q484.Curve
