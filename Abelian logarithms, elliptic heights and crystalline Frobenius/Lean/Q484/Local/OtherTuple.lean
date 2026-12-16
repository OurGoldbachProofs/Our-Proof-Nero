import Q484.Local.OtherTorsion
import Q484.AddChange.Union

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj

namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem otherTuple {K I : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (hggk : GGKComparison (K := K) A)
    (T : Type) [Fintype T] :
    ∃ H : ℝ, 0 ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (N : ℕ), 0 < N →
      ∀ t : T → A.pointsOver F, (∀ r, N • t r = 0) →
      ∃ (l : T → I) (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
        jointEnvelope (K := F) (fun z => ∃ p : T × I,
          pivotRatios e (l p.1) (t p.1) (ht p.1) p.2 = z) H := by
  obtain ⟨H,hH,h⟩ := otherTorsion e he hggk
  refine ⟨Fintype.card T * H,by positivity,?_⟩
  intro F _ _ _ N hN t htors
  have chart (r : T) : ∃ i, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := by
    have hm : e ((t r).toMul.left (⊥ : PrimeSpectrum F)) ∈ ⨆ i : I, U K i := by
      rw [Q484.Projection.ProjectiveChart.cover]
      trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
    exact ⟨i,hi⟩
  choose l ht using chart
  refine ⟨l,ht,?_⟩
  have hu := jointEnvelope_union
    (family := fun r z => ∃ j, pivotRatios e (l r) (t r) (ht r) j = z)
    (fun r => h F N hN (t r) (htors r) (l r) (ht r)) Finset.univ
  simpa only [Finset.mem_univ,true_and,Finset.card_univ,Prod.exists] using hu

end Q484.Local
