import Q484.Geometry.AmbientGroup

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] AbelianVariety.ambientTopology

theorem ambientAbelian {K : Type} [Field K] (L : Type) [NontriviallyNormedField L]
    [Algebra K L] (A : AbelianVariety K) :
    IsTopologicalAddGroup (A.pointsOver L) where
  continuous_add := fieldPoint_mul_continuous L A.variety
  continuous_neg := by
    change Continuous (fun y : A.pointsOver L => -y)
    have h : (fun y : A.pointsOver L => -y) =
        fun y => Additive.ofMul (y.toMul ≫ pointNegation A.variety) := by
      funext y
      exact congrArg Additive.ofMul (pointNegation_apply y).symm
    rw [h]
    exact fieldPoint_map_continuous L (pointNegation A.variety)

end Q484.Rank

