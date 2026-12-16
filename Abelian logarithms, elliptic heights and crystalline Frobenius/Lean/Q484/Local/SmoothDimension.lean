import Q484.Local.ClosedGroupDimension
import Q484.Local.LieBaseDimension
import Q484.Local.DimensionBase
import Q484.Spread.Group

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.TangentBase
open scoped ENat

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false

theorem smoothDimension {K : Type} [Field K] (A : AbelianVariety K) :
    topologicalKrullDim A.variety.left ≤
      (Module.finrank K (lieSpace A.variety A.origin) : WithBot ℕ∞) := by
  have : GrpObj (ambientBase A.variety (AlgebraicClosure K)) :=
    Q484.Spread.baseChangeGroup (AlgebraicClosure K) A.variety
  have : LocallyOfFiniteType (ambientBase A.variety (AlgebraicClosure K)).hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap K (AlgebraicClosure K)))
    infer_instance
  rw [← lieAlgebraicClosureDimension A]
  exact (abelianDimension_le_geometric A).trans
    (closedGroupDimension (ambientBase A.variety (AlgebraicClosure K))
      (baseOrigin (AlgebraicClosure K) A.origin))

end Q484.Local
