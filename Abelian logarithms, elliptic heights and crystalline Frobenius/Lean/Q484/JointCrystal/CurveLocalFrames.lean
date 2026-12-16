import Q484.JointCrystal.CurveAffineFrames
import Q484.JointCrystal.CurveLocalSectionPull
import Q484.JointCrystal.CurveZariskiSections
import Q484.JointCrystal.CurveRefinedCover
import Q484.JointCrystal.CurveChartIsOpen
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Readout Q484.Mixed Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

theorem curve_local_frames
    {K L I : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (p : G ⟶ A.variety) [IsMonHom p]
    (sections : ∀ a : A.variety.left, ∃ V : A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource A.variety V ⟶ G, s ≫ p = openArrow A.variety V)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a)
    [Mono i] (zero : i ≫ p = 1)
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
  choose J hJ f g hfg sec using fun j : I => curve_zariski_sections
    (chartMap A e (fun _ => j) 0) p (curve_local_section_pullback p sections (chartMap A e (fun _ => j) 0))
  letI : ∀ j, Fintype (J j) := hJ
  let B := fun t : Σ j, J j => Localization.Away (f t.1 t.2)
  let b := fun t : Σ j, J j => curveChartRefine K (f t.1 t.2) ≫ chartMap A e (fun _ => t.1) 0
  let x := fun t : Σ j, J j => curveLocalizedChart (ratios A e (fun _ => t.1) 0) (f t.1 t.2)
  choose s hs using fun t : Σ j, J j => sec t.1 t.2
  letI : ∀ t, IsOpenImmersion (b t).left := by
    intro t
    haveI : IsOpenImmersion (chartMap A e (fun _ => t.1) 0).left := by
      change IsOpenImmersion ((affine_U K t.1).preimage e).fromSpec
      infer_instance
    change IsOpenImmersion ((curveChartRefine K (f t.1 t.2)).left ≫
      (chartMap A e (fun _ => t.1) 0).left)
    infer_instance
  letI : ∀ t, IsOpenImmersion (curveChartProduct (s t) i).left := by
    intro t
    haveI : IsOpenImmersion (s t ≫ p).left := by rw [hs]; exact inferInstanceAs (IsOpenImmersion (b t).left)
    exact curveChartIsOpen (s t) i p zero ex
  exact curve_affine_frames A B b x
    (fun t => curveLocalizedChart_surjective _ _ (chartGen A.variety e he t.1))
    (curve_refined_cover A e he J f g hfg) G s p hs mul i ex m

end Q484.JointCrystal
