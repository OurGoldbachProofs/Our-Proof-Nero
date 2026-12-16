import Q484.AddChange.Pivot
import Q484.AddGraph.ChartGen

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart

namespace Q484.AddChange
attribute [local instance] sectionAlgebra

theorem ggk_chart {K I : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I) :
    ∃ z : I → Γ(A.variety.left, e ⁻¹ᵁ U K i),
      Function.Surjective (MvPolynomial.aeval (R := K) z) ∧
      ∀ (F : Type) [Field F] [Algebra K F] (y : A.pointsOver F)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
        (fun j => ambientEval (e ⁻¹ᵁ U K i) y.toMul hy (z j)) = pivotRatios e i y hy := by
  exact ⟨fun j => e.app (U K i) (sectionEquiv K i (ratio K i j)),
    chartGen A.variety e he i, fun _ _ _ _ _ => rfl⟩

end Q484.AddChange
