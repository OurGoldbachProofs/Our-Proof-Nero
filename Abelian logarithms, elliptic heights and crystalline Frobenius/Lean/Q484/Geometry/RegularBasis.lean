import Q484.Local.AmbientInverse
import Q484.Geometry.AmbientGroup
import Q484.Geometry.ChartBasis
import Q484.Geometry.LocalNorm

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
attribute [local instance] ambientTopology

set_option maxHeartbeats 800000 in
theorem regular_open_subgroup_basis {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] {n : ℕ}
    (C : E.parameters (Fin n)) (good : E.goodParameters C) :
    ∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ H : AddSubgroup (E.ambientPoints L),
      IsOpen (H : Set (E.ambientPoints L)) ∧ (H : Set (E.ambientPoints L)) ⊆ W := by
  have hgroup := E.ambientTopologicalAddGroup L
  obtain ⟨hu, ultra, _⟩ := local_norm p L
  obtain ⟨s, hs, hs0, hst, hts, ha, hi⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L))]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  exact open_subgroup_basis_of_analytic_coordinates (E.ambientCoord C) s
    (E.ambientCoord_continuousAt C 0 he) ht0 hs hs0 hst hts ha hi

end Q484.Geometry.VectorExtension
