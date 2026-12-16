import Q484.JointCrystal.CurveAffineCover
import Q484.JointCrystal.CurveRefinedPivot
import Q484.JointCrystal.CurveStandardUnits
import Q484.JointCrystal.CurvePlaceOfMaximal

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem curve_refined_cover {K I : Type} [Field K] [NumberField K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (J : I → Type) [∀ i, Fintype (J i)]
    (f g : ∀ i, J i → rings A e (fun _ => i) 0)
    (h : ∀ i, ∑ j, g i j * f i j = 1) :
    CurveAffineCover A (fun t : Σ i, J i => Localization.Away (f t.1 t.2))
      (fun t => curveChartRefine K (f t.1 t.2) ≫ chartMap A e (fun _ => t.1) 0)
      (fun t => curveLocalizedChart (ratios A e (fun _ => t.1) 0) (f t.1 t.2)) := by
  classical
  choose bad primes good using fun i =>
    curve_refined_pivot (ratios A e (fun _ => i) 0) (chartGen A.variety e he i) (f i) (g i) (h i)
  refine ⟨Finset.univ.biUnion bad, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    exact primes i q hi
  intro q hq hn v hv hvq F hF nF aF w hw hwv y
  obtain ⟨W,hW⟩ := curvePlaceOfMaximal w
  subst w
  obtain ⟨i,mem,integral⟩ := FinitePlace.integral_pivot (y.left ≫ e) W
  have hy : y.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := mem
  have hi : q ∉ bad i := fun hq' => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq'⟩)
  obtain ⟨j,ψ,comm,hψ⟩ := good i q hq hi v hv hvq F W.asIdeal
    (pointValues A e (fun _ => i) (fun _ => y) (fun _ => hy) 0)
    (by
      intro k
      obtain ⟨z,hz⟩ := integral k
      exact ⟨z,hz.trans (chartEval e i y hy k).symm⟩)
  refine ⟨⟨i,j⟩,ψ,?_,hψ⟩
  change chartPull ψ ≫ curveChartRefine K (f i j) ≫ chartMap A e (fun _ => i) 0 = y
  rw [← Category.assoc,comm]
  exact pointValues_chart A e (fun _ => i) (fun _ => y) (fun _ => hy) 0

end Q484.JointCrystal

