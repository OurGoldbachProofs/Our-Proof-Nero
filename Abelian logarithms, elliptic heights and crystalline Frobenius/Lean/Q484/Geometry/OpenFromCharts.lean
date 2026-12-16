import Q484.Geometry.CoordSplit
import Q484.Geometry.CoordProject
import Q484.Geometry.ChartExistence
import Q484.Geometry.ChartSection
import Q484.Geometry.RegularBasis
import Q484.Geometry.TorsorOpen

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology AbelianVariety.ambientTopology

set_option maxHeartbeats 1600000 in
theorem isOpenMap_project {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] :
    IsOpenMap (E.project (Over.mk (fieldSpecMap K L)) : E.ambientPoints L → A.pointsOver L) := by
  have := E.ambientTopologicalAddGroup L
  have := A.ambientTopologicalAddGroup L
  obtain ⟨_,ultra,_⟩ := local_norm p L
  obtain ⟨g,D,hd⟩ := A.exists_goodParameters
  obtain ⟨n,C,j,h,hc,hpull⟩ := E.adapted_chart D hd
  obtain ⟨s,hs,hs0,_,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra hc
  obtain ⟨t,_,ht0,htu,hut,_,_⟩ :=
    Q484.Local.ambientInverse p A.trivialExtension D ultra (A.trivial_goodParameters D hd)
  have hz : A.trivialExtension.ambientCoord D (0 : A.pointsOver L) = 0 := by
    simpa only [ht0] using hut.self_of_nhds
  have he : (0 : A.pointsOver L).toMul.left (⊥ : PrimeSpectrum L) ∈ D.U := by
    rw [← map_zero (A.extend L)]
    change (0 : A.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ D.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact D.he
  have hinj : ∃ W ∈ 𝓝 (0 : A.pointsOver L),
      Set.InjOn (A.trivialExtension.ambientCoord D) W := by
    refine ⟨{x | t (A.trivialExtension.ambientCoord D x) = x}, htu, ?_⟩
    intro x hx y hy e
    exact Eq.trans (Eq.symm hx) ((congrArg t e).trans hy)
  obtain ⟨i,hi,hi0,hi'⟩ := coordSplit L j
  obtain ⟨σ,hσ,_,hπ⟩ := chart_local_section_of_rightInverse
    (E.project (Over.mk (fieldSpecMap K L))) (E.ambientCoord C)
    (A.trivialExtension.ambientCoord D) s (fun z => z ∘ j) i
    (E.continuous_project (L := L)) (A.trivialExtension.ambientCoord_continuousAt D 0 he)
    hz hs hs0 hts hinj hi.continuousAt hi0 hi' (E.ambientCoord_project (L := L) C D j h hpull)
  exact isOpenMap_of_torsor_section _ σ hσ hπ

end
end Q484.Geometry.VectorExtension
