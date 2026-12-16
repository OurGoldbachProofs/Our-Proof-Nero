import Q484.JointCrystal.CurveGraphPull
import Q484.JointCrystal.CurveStandardUnits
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


    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i : I, chartObj A e (fun _ => i) 0 ⟶ G)
    (proj : ∀ a, schemePoints G (D a).T →+ schemePoints A.variety (D a).T)
    (inc : ∀ a, Additive (Γ((D a).T.left, ⊤)ˣ) →+ schemePoints G (D a).T)
    (hex : ∀ a, (proj a).ker ≤ (inc a).range)
    (hs : ∀ a r, proj a (Additive.ofMul ((D a).p r ≫ s (a r))) =
      Additive.ofMul ((D a).p r ≫ chartMap A e a r))

include he hex hs in
theorem curve_graph_law :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.IsMaximal] [w.asIdeal.LiesOver v],
          ∃ (pivot : (Over.mk (fieldSpecMap K F) ⟶ A.variety) → I),
          ∃ mem : ∀ y, y.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (pivot y),
          let lift := fun y : Over.mk (fieldSpecMap K F) ⟶ A.variety =>
            (Additive.ofMul (chartPull (ambientEval _ y (mem y)) ≫ s (pivot y)) :
              schemePoints G (Over.mk (fieldSpecMap K F)))
          ∀ tor : Additive Fˣ →+ schemePoints G (Over.mk (fieldSpecMap K F)),
          (∀ a (u : Over.mk (fieldSpecMap K F) ⟶ (D a).T) (g : Γ((D a).T.left, ⊤)ˣ),
            restrictPoints G u (inc a (Additive.ofMul g)) =
              tor (Additive.ofMul (Units.map (ev u).toMonoidHom g))) →
          ∀ y : Fin 3 → (Over.mk (fieldSpecMap K F) ⟶ A.variety), y 0 * y 1 = y 2 →
          ∃ t : (Localization.AtPrime w.asIdeal)ˣ,
            lift (y 0) + lift (y 1) = lift (y 2) +
              tor (Additive.ofMul (Units.map (curveFrameInclusion w.asIdeal).toMonoidHom t)) := by
  choose g hg using fun a => graphKernelUnit (chartMap A e a) (D a)
    (fun r => s (a r)) (proj a) (inc a) (hex a) (hs a)
  obtain ⟨S,primes,good⟩ := curve_standard_graph_units A e he D g
  refine ⟨S,primes,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv
  obtain ⟨pivot,mem,valid⟩ := good q hq hn v hv hvq F w
  refine ⟨pivot,mem,?_⟩
  intro lift tor htor y add
  let a := fun r => pivot (y r)
  obtain ⟨u,hu,t,ht⟩ := valid y add
  refine ⟨t,?_⟩
  have H := htor a u (g a)
  have ht' : Units.map (ev u).toMonoidHom (g a) =
      Units.map (curveFrameInclusion w.asIdeal).toMonoidHom t := Units.ext ht
  rw [hg,map_sub,map_add,ht'] at H
  change Additive.ofMul (u ≫ (D a).p 0 ≫ s (a 0)) +
    Additive.ofMul (u ≫ (D a).p 1 ≫ s (a 1)) -
    Additive.ofMul (u ≫ (D a).p 2 ≫ s (a 2)) = _ at H
  have hp : ∀ r, u ≫ (D a).p r = chartPull (pointValues A e a y (fun r => mem (y r)) r) := hu
  simp only [← Category.assoc,hp] at H
  rw [add_comm (lift (y 2))]
  exact sub_eq_iff_eq_add.mp H

end Q484.JointCrystal
