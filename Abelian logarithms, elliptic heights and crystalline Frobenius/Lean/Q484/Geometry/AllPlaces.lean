import Q484.Geometry.GlobalCover
import Q484.Geometry.Bost

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
attribute [local instance] VectorExtension.ambientTopology


theorem universalLogarithm_of_local_grids
    (milne : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (A : AbelianVariety K), A.MilneFiniteFlat)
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
  exact E.independent_of_local_grids p C good (E.cover_open_subgroup p)
    (milne K A) (levels K p L dense A E hu n C good)

theorem abelianLogarithm_of_universal
    (classification : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (A : AbelianVariety K), VectorExtension.BostClassification A)
    (universal : allPlacesUniversalLogarithm) :
    allPlacesAbelianLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A g D hd
  obtain ⟨E,hu⟩ := VectorExtension.exists_universal_of_classification (classification K A)
  obtain ⟨n,C,_,_,good,_⟩ := E.adapted_chart D hd
  exact E.chart_quotient p D hd (E.cover_open_subgroup p)
    (E.regular_open_subgroup_basis p L C good) (universal K p L dense A E hu).2

end
end Q484.Geometry

