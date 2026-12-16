import Q484.Spread.CountGraph
import Q484.Spread.Closed

namespace Q484.Spread
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Q484.Geometry Q484.Rank

theorem geometric_countable (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K] [Countable K] : Countable (geometricEndomorphisms A K) := by
  letI := countable_closed K (pullback.fst (baseOver A K).hom A.variety.hom ≫
    pullback.snd A.variety.hom (fieldSpecMap ℚ K))
  exact geometric_count_of_closed A K

end Q484.Spread
