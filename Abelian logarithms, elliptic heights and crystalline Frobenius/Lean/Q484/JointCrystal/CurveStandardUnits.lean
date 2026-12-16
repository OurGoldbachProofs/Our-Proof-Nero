import Q484.JointCrystal.CurveGraphPlaces
import Q484.JointCrystal.CurveIntegralPivot
import Q484.AddGraph.Points
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {K I : Type} [Field K] [NumberField K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (D : ∀ a : Fin 3 → I, Standard A e a)

include he in
theorem curve_standard_graph_units (g : ∀ a, Γ((D a).T.left, ⊤)ˣ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.IsMaximal] [w.asIdeal.LiesOver v],
          ∃ (pivot : (Over.mk (fieldSpecMap K F) ⟶ A.variety) → I),
          ∃ mem : ∀ y, y.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (pivot y),
          ∀ y : Fin 3 → (Over.mk (fieldSpecMap K F) ⟶ A.variety),
          y 0 * y 1 = y 2 →
          let a := fun r => pivot (y r)
          ∃ u : Over.mk (fieldSpecMap K F) ⟶ (D a).T,
            (∀ r, u ≫ (D a).p r = chartPull (pointValues A e a y (fun r => mem (y r)) r)) ∧
            ∃ t : (Localization.AtPrime w.asIdeal)ˣ, ev u (g a).val = curveFrameInclusion w.asIdeal t := by
  classical
  choose bad primes good using fun a => curve_graph_at_places (chartMap A e a) (ratios A e a)
    (fun r => chartGen A.variety e he (a r)) (D a) (g a)
  refine ⟨Finset.univ.biUnion bad,?_,?_⟩
  · intro q hq
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hq
    exact primes a q ha
  intro q hq hn v hv hvq F hF nF aF w hw hwv
  choose pivot mem integral using fun y : Over.mk (fieldSpecMap K F) ⟶ A.variety =>
    FinitePlace.integral_pivot (y.left ≫ e) w
  refine ⟨pivot,mem,?_⟩
  intro y add a
  have hy : ∀ r, (y r).left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (a r) := fun r => mem (y r)
  have hp := pointValues_chart A e a y hy
  have hbad : q ∉ bad a := fun h => hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,h⟩)
  obtain ⟨u,hu,hunit⟩ := good a q hq hbad v hv hvq F w.asIdeal
    (pointValues A e a y hy) (by rw [hp,hp,hp]; exact add)
    (by
      intro r i
      obtain ⟨z,hz⟩ := integral (y r) i
      exact ⟨z,hz.trans (chartEval e (a r) (y r) (hy r) i).symm⟩)
  exact ⟨u,hu,hunit⟩

end Q484.JointCrystal
