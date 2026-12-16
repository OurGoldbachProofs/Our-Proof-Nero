import Q484.Geometry.ClosedDense
import Q484.Geometry.ClosedPoint
import Q484.Geometry.OrbitSupport

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

variable {K : Type} [Field K] [IsAlgClosed K]

theorem denseRange_pointSupport (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] :
    DenseRange (pointSupport X) := by
  apply (dense_closedPoints_over_field X).mono
  intro z hz
  exact exists_point_of_closed X z hz

theorem AbelianVariety.cyclicDense_iff_denseRange (A : AbelianVariety K) (P : A.points) :
    A.cyclicDense P ↔ DenseRange (fun n : ℤ => pointSupport A.variety (n • P).toMul) :=
  A.cyclicDense_iff_of_support_dense (denseRange_pointSupport A.variety) P

end Q484.Geometry
