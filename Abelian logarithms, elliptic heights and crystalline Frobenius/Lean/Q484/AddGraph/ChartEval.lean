import Q484.Projection.ProjectiveChartRing
import Q484.Geometry.AffineEval
import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry
open Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddGraph

variable {I K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Over (Spec (.of K))} (e : X.left ⟶ space I K) (i : I)
    (x : Over.mk (fieldSpecMap K L) ⟶ X)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i)

theorem chartEval (j : I) :
    ambientEval (e ⁻¹ᵁ U K i) x hx (e.app (U K i) (sectionEquiv K i (ratio K i j))) =
      sectionValue (U K i) (sectionEquiv K i (ratio K i j)) (x.left ≫ e) hx :=
  sectionValue_pull e (U K i) (sectionEquiv K i (ratio K i j)) x.left hx

end Q484.AddGraph
