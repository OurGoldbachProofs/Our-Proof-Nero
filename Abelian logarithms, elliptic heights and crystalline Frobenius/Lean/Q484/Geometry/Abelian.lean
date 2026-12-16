import Q484.Geometry.Points
import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section

universe u

/-- A smooth proper commutative group scheme with connected geometric
fiber over a field. The fiber is taken over its algebraic closure. -/
structure AbelianVariety (K : Type u) [Field K] where
  variety : Over (Spec (.of K))
  [group : GrpObj variety]
  [comm : IsCommMonObj variety]
  [smooth : Smooth variety.hom]
  [proper : IsProper variety.hom]
  connected : ConnectedSpace ↥(Limits.pullback variety.hom
    (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{u})

attribute [instance] AbelianVariety.group AbelianVariety.comm
  AbelianVariety.smooth AbelianVariety.proper

namespace AbelianVariety

variable {K : Type u} [Field K] (A : AbelianVariety K)

abbrev points := schemePoints A.variety (fieldSource K)
abbrev pointsOver (L : Type u) [Field L] [Algebra K L] :=
  schemePoints A.variety (Over.mk (fieldSpecMap K L))

def extend (L : Type u) [Field L] [Algebra K L] :
    A.points →+ A.pointsOver L :=
  restrictPoints A.variety (fieldPointArrow K L)

theorem extend_injective (L : Type u) [Field L] [Algebra K L] :
    Function.Injective (A.extend L) := fieldPoints_injective K L A.variety

end AbelianVariety
end
end Q484.Geometry


