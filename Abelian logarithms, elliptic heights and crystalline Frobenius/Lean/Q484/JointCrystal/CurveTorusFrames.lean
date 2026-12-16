import Q484.JointCrystal.CurveSchemeFrames
import Q484.JointCrystal.CurveGraphTorus
import Q484.JointCrystal.CurveFieldTorus
import Q484.JointCrystal.CurveTorusReadout
import Q484.JointCrystal.CurvePushPoints
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Mixed Q484.Geometry Q484.AddGraph Q484.Local Q484.Readout Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem curve_torus_frames
    {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i : I, chartObj A e (fun _ => i) 0 ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p]
    (hs : ∀ i, s i ≫ p = chartMap A e (fun _ => i) 0)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a)
    (chart : ∀ j, ∃ (V : G.left.Opens) (r : V.toScheme ⟶ (schemeTorus K Unit).left),
      ∀ (u : Over.mk (fieldSpecMap K L) ⟶ chartObj A e (fun _ => j) 0) (t : Lˣ),
        ∃ z : Spec (.of L) ⟶ V.toScheme,
          z ≫ V.ι = ((u ≫ s j) * (schemeTorusPoints K L Unit (fun _ => t) ≫ i)).left ∧
          z ≫ r = (schemeTorusPoints K L Unit (fun _ => t)).left)
    (m : fieldRows G K) :
    let incL := (mapFieldPoints (L := L) i).comp (curveFieldEquiv mul L).toAddMonoidHom
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (M : IntermediateField K L) [NumberField M]
          (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
          let torus := incL.comp (curveUnitsHom
            ((algebraMap M L).comp (curveFrameInclusion w).toRingHom))
          ∃ lift : fieldRows A.variety M → fieldRows G L,
            (∀ a, mapFieldPoints p (lift a) = towerPoints K M L A.variety a) ∧
            (∀ a b, ∃ t, lift a + lift b = lift (a+b) + torus t) ∧
            (∃ a t, towerPoints K K L G m = lift a + torus t) ∧
            ∀ a, ∃ (V : G.left.Opens) (z : Γ(G.left,V)),
              ∀ t, curveFrameSection V z (lift a + incL t) = (t.toMul : L) := by
  refine curve_scheme_frames A e he G s p hs (schemeTorus K Unit) i ex
    (fun U h => by letI := h; exact curveGraphTorusAdd U mul)
    (fun F _ _ => curveFieldEquiv mul F)
    (fun F _ _ _ _ t => curveFieldEquiv_nat mul L F t) ?_ ?_ m
  · intro F hF aF U h u g
    letI := h
    exact curveGraphTorus_ev U mul u g
  · intro j
    obtain ⟨V,r,hr⟩ := chart j
    refine ⟨V,curveTorusReadout (G := G) V r,?_⟩
    intro u t
    obtain ⟨z,hz,ht⟩ := hr u t.toMul
    exact curve_torus_readout V r _ t.toMul z hz ht

end Q484.JointCrystal
