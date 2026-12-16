import Q484.JointCrystal.CurveGraphPlaces
import Q484.JointCrystal.CurvePushPoints
import Q484.JointCrystal.CurveGraphTorus
import Q484.JointCrystal.CurveFieldTorus

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Readout Q484.Mixed Q484.AddSection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem curve_affine_law
    {K I J : Type} [Field K] [NumberField K] [Fintype I]
    (A : AbelianVariety K)
    (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    (f : ∀ i, Over.mk (chartBase K (B i)) ⟶ A.variety)
    (x : ∀ i, J → B i) (hx : ∀ i, Function.Surjective (MvPolynomial.aeval (R := K) (x i)))
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i, Over.mk (chartBase K (B i)) ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p] (hs : ∀ i, s i ≫ p = f i)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ (a : Fin 3 → I) (φ : ∀ r, B (a r) →ₐ[K] F),
          (chartPull (φ 0) ≫ f (a 0)) * (chartPull (φ 1) ≫ f (a 1)) = chartPull (φ 2) ≫ f (a 2) →
          (∀ r j, ∃ z, curveFrameInclusion w z = φ r (x (a r) j)) →
          ∃ t : (Localization.AtPrime w)ˣ,
          Additive.ofMul (chartPull (φ 0) ≫ s (a 0)) + Additive.ofMul (chartPull (φ 1) ≫ s (a 1)) =
            Additive.ofMul (chartPull (φ 2) ≫ s (a 2)) +
              mapFieldPoints i (curveFieldEquiv mul F
                (Additive.ofMul (Units.map (curveFrameInclusion w).toMonoidHom t))) := by
  classical
  let D := fun a : Fin 3 → I => Classical.choice
    (exists_model A (fun r => B (a r)) (fun r => f (a r)))
  letI : ∀ a, IsAffine (D a).T.left := fun a => (D a).affine
  have kernel (a : Fin 3 → I) := graphKernelUnit (fun r => f (a r)) (D a)
    (fun r => s (a r)) (curvePushPoints p (D a).T)
    ((curvePushPoints i (D a).T).comp (curveGraphTorusAdd (D a).T mul).toAddMonoidHom)
    (curve_push_exact p i ex _ (curveGraphTorusAdd (D a).T mul)) (by
      intro r
      change Additive.ofMul (((D a).p r ≫ s (a r)) ≫ p) = _
      rw [Category.assoc,hs])
  choose g hg using kernel
  choose bad primes good using fun a : Fin 3 → I => curve_graph_at_places
    (fun r => f (a r)) (fun r => x (a r)) (fun r => hx (a r)) (D a) (g a)
  refine ⟨Finset.univ.biUnion bad,?_,?_⟩
  · intro q hq
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hq
    exact primes a q ha
  intro q hq hn v hv hvq F hF nF aF w hw hwv a φ add integ
  have hbad : q ∉ bad a := fun h => hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,h⟩)
  obtain ⟨u,hu,t,ht⟩ := good a q hq hbad v hv hvq F w φ add integ
  have H := congrArg (restrictPoints G u) (hg a)
  have ht' : Units.map (ev u).toMonoidHom (g a) =
      Units.map (curveFrameInclusion w).toMonoidHom t := Units.ext ht
  rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,curve_push_natural,
    curveGraphTorus_ev,ht',map_sub,map_add] at H
  refine ⟨t,?_⟩
  change _ = Additive.ofMul (u ≫ (D a).p 0 ≫ s (a 0)) +
    Additive.ofMul (u ≫ (D a).p 1 ≫ s (a 1)) -
    Additive.ofMul (u ≫ (D a).p 2 ≫ s (a 2)) at H
  simp only [← Category.assoc,hu] at H
  rw [add_comm (Additive.ofMul (chartPull (φ 2) ≫ s (a 2)))]
  exact sub_eq_iff_eq_add.mp H.symm

end Q484.JointCrystal
