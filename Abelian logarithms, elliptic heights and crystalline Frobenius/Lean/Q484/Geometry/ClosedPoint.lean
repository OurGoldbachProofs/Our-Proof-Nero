import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

universe u

theorem exists_point_of_closed {K : Type u} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [LocallyOfFiniteType A.hom]
    (z : A.left) (hz : IsClosed {z}) :
    ∃ x : fieldSource K ⟶ A, pointSupport A x = z := by
  refine ⟨Over.homMk (pointOfClosedPoint A.hom z hz)
    (pointOfClosedPoint_comp A.hom z hz), ?_⟩
  exact pointOfClosedPoint_apply A.hom z hz (⊥ : PrimeSpectrum K)

end Q484.Geometry
