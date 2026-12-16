import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

/-- Closed points are dense over any field, with no quasi-compactness assumption. -/
theorem dense_closedPoints_over_field {K : Type*} [Field K]
    (A : Over (Spec (.of K))) [LocallyOfFiniteType A.hom] :
    Dense (closedPoints ↥A.left) := by
  have : JacobsonSpace ↥A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  exact dense_iff_closure_eq.mpr closure_closedPoints

end Q484.Geometry
