import Q484.Geometry.ProjectedGrids
import Q484.Geometry.AmbientGroup
import Q484.Geometry.LocalNorm
import Q484.Local.AmbientInverse

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
attribute [local instance] ambientTopology

theorem independent_of_local_grids (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (cover : ∀ H : AddSubgroup (E.ambientPoints L), IsOpen (H : Set (E.ambientPoints L)) →
      ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    (milne : A.MilneFiniteFlat)
    (levels : ∀ log : E.points →+ (Fin d → L), E.normalizedLog p C log →
      ∃ W ∈ 𝓝 (0 : E.ambientPoints L), ∀ y : E.points,
        restrictPoints E.total (fieldPointArrow K L) y ∈ W →
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • E.project (fieldSource K) y).toMul) →
        ∃ (τ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ),
          τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ log : E.points →+ (Fin d → L), E.normalizedLog p C log ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        AlgebraicIndependent K (log x) := by
  have := E.ambientTopologicalAddGroup L
  obtain ⟨hu,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,hs,hs0,hst,hts,ha,hi⟩ := Q484.Local.ambientInverse p E C ultra good
  exact E.independent_of_neighbourhood_grids_cover C p (Fact.out : p.Prime).pos hc
    integral good cover s hs hs0 hst hts ha hi milne levels

end
end Q484.Geometry.VectorExtension
