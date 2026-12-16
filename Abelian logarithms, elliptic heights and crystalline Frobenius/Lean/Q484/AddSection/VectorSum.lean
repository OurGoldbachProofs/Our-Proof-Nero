import Q484.Geometry.TorsorDifference

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection

/-- Translating both summands contributes their two translations and
the difference between the sum of the reference lifts and the target. -/
theorem torsorDifference_sum {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) {T : Over (Spec (.of K))}
    (a b x y z : schemePoints E.total T)
    (ha : E.project T a = E.project T x) (hb : E.project T b = E.project T y)
    (hz : E.project T (x + y) = E.project T z)
    (hab : E.project T (a + b) = E.project T z) :
    E.torsorDifference (a + b).toMul z.toMul hab =
      E.torsorDifference a.toMul x.toMul ha + E.torsorDifference b.toMul y.toMul hb +
        E.torsorDifference (x + y).toMul z.toMul hz := by
  change a.toMul ≫ E.projection = x.toMul ≫ E.projection at ha
  change b.toMul ≫ E.projection = y.toMul ≫ E.projection at hb
  change (x + y).toMul ≫ E.projection = z.toMul ≫ E.projection at hz
  change (a + b).toMul ≫ E.projection = z.toMul ≫ E.projection at hab
  apply E.faithful T
  rw [map_add (E.kernel T), map_add (E.kernel T), E.torsorDifference_spec, E.torsorDifference_spec,
    E.torsorDifference_spec, E.torsorDifference_spec]
  change a + b - z = (a - x) + (b - y) + (x + y - z)
  abel

end Q484.AddSection
