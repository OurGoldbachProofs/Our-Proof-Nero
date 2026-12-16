import Q484.Spread.Count
import Q484.Rank.BaseReduced

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Spread

theorem countable_variety_hom {K : Type} [Field K] [Countable K] (A C : AbelianVariety K) :
    Countable (A.variety ⟶ C.variety) := by
  letI := countable_closed K (pullback.fst A.variety.hom C.variety.hom ≫ A.variety.hom)
  letI := Q484.Rank.reduced_smooth_scheme A.variety.hom
  apply Function.Injective.countable (f := fun f : A.variety ⟶ C.variety =>
    closedGraph A.variety.hom C.variety.hom f.left (Over.w f))
  intro f g h
  apply Over.OverMorphism.ext
  simpa only [Category.id_comp] using graph_eval A.variety.hom C.variety.hom
    (𝟙 A.variety.left) f.left g.left (Over.w f) (Over.w g) h

end Q484.Curve
