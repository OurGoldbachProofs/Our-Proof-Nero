import Q484.Geometry.CoverLog

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (C : E.parameters ρ)
attribute [local instance] ambientTopology


theorem normalizedLog_of_analytic_coordinates [CharZero L] [CompleteSpace L]
    [IsUltrametricDist (ρ → L)] [IsTopologicalAddGroup (E.ambientPoints L)]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (compact : ∀ x : E.points, ∃ B : AddSubgroup (E.ambientPoints L),
      IsCompact (B : Set (E.ambientPoints L)) ∧ restrictPoints E.total (fieldPointArrow K L) x ∈ B)
    (s : (ρ → L) → E.ambientPoints L)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hst : ∀ᶠ x in 𝓝 (0 : E.ambientPoints L), s (E.ambientCoord C x) = x)
    (hts : ∀ᶠ x in 𝓝 (0 : ρ → L), E.ambientCoord C (s x) = x)
    (ha : AnalyticAt L (fun z : (ρ → L) × (ρ → L) => E.ambientCoord C (s z.1 + s z.2)) 0)
    (hi : AnalyticAt L (fun x : ρ → L => E.ambientCoord C (-s x)) 0) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log := by
  exact normalizedLog_of_analytic_coordinates_cover E C p hp hc integral good
    (positive_cover_of_compact (restrictPoints E.total (fieldPointArrow K L)) compact) s hs hs0 hst hts ha hi

end
end Q484.Geometry.VectorExtension
