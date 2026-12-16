import Q484.Geometry.FlowCoordinates
import Q484.Geometry.NeighbourhoodGrids

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    [IsScalarTower ℚ K L] {A : AbelianVariety K} (E : VectorExtension A)
    {d : ℕ} [IsUltrametricDist (Fin d → L)]
attribute [local instance] ambientTopology

theorem independent_of_flow_grids [IsTopologicalAddGroup (E.ambientPoints L)]
    (C : E.parameters (Fin d)) (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (compact : ∀ x : E.points, ∃ B : AddSubgroup (E.ambientPoints L),
      IsCompact (B : Set (E.ambientPoints L)) ∧ restrictPoints E.total (fieldPointArrow K L) x ∈ B)
    (flow : (Fin d → L) → E.ambientPoints L)
    (hf : ContinuousAt flow 0) (hf0 : flow 0 = 0)
    (hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U)
    (hadd : ∀ᶠ z : (Fin d → L) × (Fin d → L) in 𝓝 0,
      flow (z.1 + z.2) = flow z.1 + flow z.2)
    (hg : AnalyticAt L (E.ambientCoord C ∘ flow) 0)
    (axes : ∀ i : Fin d, HasDerivAt (fun z : L => E.ambientCoord C (flow (Pi.single i z)))
      (Pi.single i 1) 0)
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
  let i := restrictPoints E.total (fieldPointArrow K L)
  have hz : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    rw [← map_zero i, ambientCoord_extend]
    funext j
    rw [parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K L) (good.1 j)).trans (map_zero _)
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  obtain ⟨s, hs, hs0, hst, hts, ha, hi⟩ := analytic_coordinates_of_flow flow
    (E.ambientCoord C) hf hf0 (E.ambientCoord_continuousAt C 0 he) hz hinj hadd hg axes
  exact E.independent_of_neighbourhood_grids C p hp hc integral good compact
    s hs hs0 hst hts ha hi milne levels

end Q484.Geometry.VectorExtension
