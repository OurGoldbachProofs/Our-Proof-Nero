import Q484.Geometry.Abelian
import Q484.Projection.ProjectiveChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart

namespace Q484.Projection.Veronese

attribute [local instance] MvPolynomial.weightedGradedAlgebra

instance separated_projection (ι F : Type) [Field F] : IsSeparated (projection ι F) := by
  unfold projection
  infer_instance

variable {ι F : Type} [Field F] (A : AbelianVariety F)
  (f : A.variety.left ⟶ space ι F) (hf : f ≫ projection ι F = A.variety.hom)

include hf

theorem proper_of_abelian : IsProper f := by
  have : IsProper (f ≫ projection ι F) := by rw [hf]; infer_instance
  exact IsProper.of_comp f (projection ι F)

theorem isClosedMap_of_abelian : IsClosedMap f := by
  have := proper_of_abelian A f hf
  exact f.isClosedMap

theorem isClosed_range_of_abelian : IsClosed (Set.range f) :=
  (isClosedMap_of_abelian A f hf).isClosed_range

end Q484.Projection.Veronese
