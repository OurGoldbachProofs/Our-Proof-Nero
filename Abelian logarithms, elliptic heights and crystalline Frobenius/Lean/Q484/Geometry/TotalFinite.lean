import Q484.Geometry.UniversalQuotient
import Q484.Geometry.LieFinite

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem VectorExtension.tangent_finite :
    FiniteDimensional K (lieSpace E.total E.origin) := by
  have ht : LocallyOfFiniteType E.total.hom := by
    rw [← Over.w E.projection]
    infer_instance
  exact lieSpace_finite E.total E.origin

end Q484.Geometry
