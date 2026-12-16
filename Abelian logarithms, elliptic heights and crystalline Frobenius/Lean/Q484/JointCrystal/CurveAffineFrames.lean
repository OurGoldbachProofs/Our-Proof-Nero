import Q484.JointCrystal.CurveAffineLaw
import Q484.JointCrystal.CurveAffineCover
import Q484.JointCrystal.CurveAffineMark
import Q484.JointCrystal.CurveChartProduct
import Q484.JointCrystal.CurveTorusReadout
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

theorem curve_affine_frames
    {K L I J : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [Fintype I]
    (A : AbelianVariety K)
    (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    (f : ∀ i, Over.mk (chartBase K (B i)) ⟶ A.variety)
    (x : ∀ i, J → B i) (hx : ∀ i, Function.Surjective (MvPolynomial.aeval (R := K) (x i)))
    (cover : CurveAffineCover A B f x) [∀ a, IsOpenImmersion (f a).left]
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i, Over.mk (chartBase K (B i)) ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p] (hs : ∀ i, s i ≫ p = f i)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a)
    [∀ j, IsOpenImmersion (curveChartProduct (s j) i).left]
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
  classical
  intro incL
  let incF : ∀ (F : Type) [Field F] [Algebra K F], Additive Fˣ →+ fieldRows G F :=
    fun F _ _ => (mapFieldPoints i).comp (curveFieldEquiv mul F).toAddMonoidHom
  have natF : ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] t,
      towerPoints K F L G (incF F t) = incL (curveUnitsHom (algebraMap F L) t) := by
    intro F hF aF aL st t
    exact (curve_push_natural i (towerArrow K F L) (curveFieldEquiv mul F t)).trans
      (congrArg (curvePushPoints i _) (curveFieldEquiv_nat mul L F t))
  obtain ⟨S,hS,law⟩ := curve_affine_law A B f x hx G s p hs mul i ex
  obtain ⟨T,hT,mark⟩ := curve_affine_mark A B f s p hs (incF K)
    (curve_push_exact p i ex _ (curveFieldEquiv mul K)) incL (natF K) m
  obtain ⟨R,hR,good⟩ := cover
  refine ⟨S ∪ T ∪ R,?_,?_⟩
  · intro q h
    simp only [Finset.mem_union] at h
    exact h.elim (fun h' => h'.elim (hS q) (hT q)) (hR q)
  intro q hq hn v hv hvq M nM w hw hwv torus
  simp only [Finset.mem_union,not_or] at hn
  choose a φ proj integ using good q hq hn.2 v hv hvq M w
  let l : fieldRows A.variety M → fieldRows G M := fun y =>
    Additive.ofMul (chartPull (φ y.toMul) ≫ s (a y.toMul))
  refine ⟨fun y => towerPoints K M L G (l y),?_,?_,?_,?_⟩
  · intro y
    change Additive.ofMul ((towerArrow K M L ≫ chartPull (φ y.toMul) ≫ s (a y.toMul)) ≫ p) =
      Additive.ofMul (towerArrow K M L ≫ y.toMul)
    rw [Category.assoc,Category.assoc,hs,proj]
  · intro y z
    let b := ![y.toMul,z.toMul,(y+z).toMul]
    obtain ⟨u,hu⟩ := law q hq hn.1.1 v hv hvq M w (fun r => a (b r)) (fun r => φ (b r))
      (by rw [proj,proj,proj]; rfl) (fun r => integ (b r))
    refine ⟨Additive.ofMul u,?_⟩
    change l y + l z = l (y+z) + incF M
      (Additive.ofMul (Units.map (curveFrameInclusion w).toMonoidHom u)) at hu
    rw [← map_add,hu,map_add,natF]
    rfl
  · let y := towerPoints K K M A.variety (mapFieldPoints p m)
    exact ⟨y,mark q hq hn.1.2 v hv hvq M w (a y.toMul) (φ y.toMul) (proj y.toMul)⟩
  · intro y
    obtain ⟨V,r,hr⟩ := curve_chart_product (L := L) (s (a y.toMul)) i
    refine ⟨V,curveTorusReadout (G := G) V r,?_⟩
    intro t
    obtain ⟨z,hz,ht⟩ := hr (towerArrow K M L ≫ chartPull (φ y.toMul)) t.toMul
    rw [Category.assoc] at hz
    exact curve_torus_readout V r _ t.toMul z hz ht

end Q484.JointCrystal
