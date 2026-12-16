import Q484.Geometry.ProjectedGrids
import Q484.Geometry.AmbientGroup
import Q484.Geometry.KernelContinuity
import Q484.Geometry.TorsorOpen

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    [IsScalarTower ℚ K L] {A : AbelianVariety K} (E : VectorExtension A)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] [IsUltrametricDist (ρ → L)]
attribute [local instance] ambientTopology AbelianVariety.ambientTopology

theorem independent_of_torsor_grids
    (C : E.parameters ρ) (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (U : A.variety.left.Opens) (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total) (hσ : σ ≫ E.projection = openArrow A.variety U)
    (hb : ∀ y : A.points, ∃ B : AddSubgroup (A.pointsOver L),
      IsCompact (B : Set (A.pointsOver L)) ∧ A.extend L y ∈ B)
    (s : (ρ → L) → E.ambientPoints L)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : E.ambientPoints L), s (E.ambientCoord C x) = x)
    (hts : ∀ᶠ x in 𝓝 (0 : ρ → L), E.ambientCoord C (s x) = x)
    (ha : AnalyticAt L (fun z : (ρ → L) × (ρ → L) => E.ambientCoord C (s z.1 + s z.2)) 0)
    (hi : AnalyticAt L (fun x : ρ → L => E.ambientCoord C (-s x)) 0)
    (milne : A.MilneFiniteFlat)
    (levels : ∀ log : E.points →+ (ρ → L), E.normalizedLog p C log →
      ∃ W ∈ 𝓝 (0 : E.ambientPoints L), ∀ y : E.points,
        restrictPoints E.total (fieldPointArrow K L) y ∈ W →
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • E.project (fieldSource K) y).toMul) →
        ∃ (τ : ℂ) (M : Matrix ρ ρ ℂ) (b : ρ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        AlgebraicIndependent K (log x) := by
  letI := E.ambientTopologicalAddGroup L
  letI := A.ambientTopologicalAddGroup L
  have ho := E.isOpenMap_project_of_section (L := L) U he σ hσ
  exact E.independent_of_neighbourhood_grids_cover C p hp hc integral good
    (E.cover_of_compact_projection L p hp hc ho hb) s hs hs0 hst hts ha hi milne levels

end
end Q484.Geometry.VectorExtension
