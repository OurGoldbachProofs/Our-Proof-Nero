import Q484.JointCrystal.CurveStandardFrames
import Q484.JointCrystal.CurvePushPoints
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Readout Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem curve_scheme_frames
    {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i : I, chartObj A e (fun _ => i) 0 ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p]
    (hs : ∀ i, s i ≫ p = chartMap A e (fun _ => i) 0)
    (T : Over (Spec (.of K))) [GrpObj T] [IsCommMonObj T]
    (i : T ⟶ G) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a)
    (af : ∀ U : Over (Spec (.of K)), IsAffine U.left →
      Additive (Γ(U.left, ⊤)ˣ) ≃+ schemePoints T U)
    (ft : ∀ (F : Type) [Field F] [Algebra K F], Additive Fˣ ≃+ fieldRows T F)
    (nat : ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] t,
      towerPoints K F L T (ft F t) = ft L (curveUnitsHom (algebraMap F L) t))
    (evNat : ∀ (F : Type) [Field F] [Algebra K F] (U : Over (Spec (.of K))) (h : IsAffine U.left)
      (u : Over.mk (fieldSpecMap K F) ⟶ U) (g : Γ(U.left, ⊤)ˣ),
      restrictPoints T u (af U h (Additive.ofMul g)) =
        ft F (Additive.ofMul (Units.map (ev u).toMonoidHom g)))
    (triv : ∀ j, ∃ (V : G.left.Opens) (z : Γ(G.left,V)),
      ∀ (u : Over.mk (fieldSpecMap K L) ⟶ chartObj A e (fun _ => j) 0) t,
        curveFrameSection V z (Additive.ofMul (u ≫ s j) + mapFieldPoints i (ft L t)) = (t.toMul : L))
    (m : fieldRows G K) :
    let incL := (mapFieldPoints (L := L) i).comp (ft L).toAddMonoidHom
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
  classical
  intro incL
  let D : ∀ a : Fin 3 → I, Standard A e a := fun a => Classical.choice (standard_exists A e a)
  let incF : ∀ (F : Type) [Field F] [Algebra K F], Additive Fˣ →+ fieldRows G F :=
    fun F _ _ => (mapFieldPoints i).comp (ft F).toAddMonoidHom
  have natF : ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] t,
      towerPoints K F L G (incF F t) = incL (curveUnitsHom (algebraMap F L) t) := by
    intro F hF aF aL st t
    exact (curve_push_natural i (towerArrow K F L) (ft F t)).trans
      (congrArg (curvePushPoints i _) (nat F t))
  refine curve_standard_frames A e he D G s p hs (fun a => curvePushPoints p (D a).T)
    (fun _ _ => rfl) (fun a => (curvePushPoints i (D a).T).comp
      (af (D a).T (D a).affine).toAddMonoidHom)
    (fun a => curve_push_exact p i ex _ (af (D a).T (D a).affine))
    (incF K) (curve_push_exact p i ex _ (ft K)) incL (natF K)
    (fun M => incF M) (fun M => natF M) ?_ triv m
  intro M a u g
  exact (curve_push_natural i u (af (D a).T (D a).affine (Additive.ofMul g))).trans
    (congrArg (curvePushPoints i _) (evNat M (D a).T (D a).affine u g))

end Q484.JointCrystal
