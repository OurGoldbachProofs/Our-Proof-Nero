import Q484.Geometry.AllPlaces
import Q484.Geometry.DenseGrids

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
attribute [local instance] VectorExtension.ambientTopology


theorem universalLogarithm_of_grids
    (levels : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
      ∀ log : E.points →+ (Fin n → L), E.normalizedLog p C log →
        ∃ W ∈ 𝓝 (0 : E.ambientPoints L), ∀ y : E.points,
          restrictPoints E.total (fieldPointArrow K L) y ∈ W →
          DenseRange (fun m : ℤ => pointSupport A.variety
            (m • E.project (fieldSource K) y).toMul) →
          ∃ (τ : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ),
            τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    allPlacesUniversalLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A E hu
  refine ⟨E.project_surjective (L := K) (𝟙 (Spec (.of K))), ?_⟩
  intro n C good
  exact E.independent_of_dense_grids p C good (levels K p L dense A E hu n C good)

end
end Q484.Geometry
