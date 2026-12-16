import Q484.Rank.BaseReduced

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

variable {K : Type} [Field K] (C D : AbelianVariety K)
    (f : C.variety ⟶ D.variety) [Etale f.left]

theorem polar_product_smooth :
    Smooth (pullback.fst f.left f.left ≫ C.variety.hom) := by
  have : Etale (pullback.fst f.left f.left) := inferInstance
  infer_instance

theorem polar_product_reduced :
    AlgebraicGeometry.IsReduced (pullback f.left f.left : Scheme) := by
  have := polar_product_smooth C D f
  exact reduced_smooth_scheme (pullback.fst f.left f.left ≫ C.variety.hom)

end Q484.Rank
