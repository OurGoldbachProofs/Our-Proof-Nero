import Q484.Mixed.SchemeTorus
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Mixed Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (s : X ⟶ G) (i : schemeTorus K Unit ⟶ G)

noncomputable def curveChartProduct : X ⨯ schemeTorus K Unit ⟶ G :=
  (prod.fst ≫ s) * (prod.snd ≫ i)

theorem curve_chart_product [IsOpenImmersion (curveChartProduct s i).left] :
    ∃ (V : G.left.Opens) (r : V.toScheme ⟶ (schemeTorus K Unit).left),
      ∀ (u : Over.mk (fieldSpecMap K L) ⟶ X) (t : Lˣ),
        ∃ z : Spec (.of L) ⟶ V.toScheme,
          z ≫ V.ι = ((u ≫ s) * (schemeTorusPoints K L Unit (fun _ => t) ≫ i)).left ∧
          z ≫ r = (schemeTorusPoints K L Unit (fun _ => t)).left := by
  let f := (curveChartProduct s i).left
  let V := f.opensRange
  have h : Set.range V.ι ⊆ Set.range f := by
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let b := IsOpenImmersion.lift f V.ι h
  refine ⟨V,b ≫ (prod.snd : X ⨯ schemeTorus K Unit ⟶ schemeTorus K Unit).left,?_⟩
  intro u t
  let a := schemeTorusPoints K L Unit (fun _ => t)
  let y := prod.lift u a
  have h' : Set.range (y.left ≫ f) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact ⟨y.left z,rfl⟩
  let z := IsOpenImmersion.lift V.ι (y.left ≫ f) h'
  have hz : z ≫ V.ι = y.left ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hb : z ≫ b = y.left := by
    apply (cancel_mono f).mp
    rw [Category.assoc,show b ≫ f = V.ι from IsOpenImmersion.lift_fac _ _ _,hz]
  refine ⟨z,?_,?_⟩
  · rw [hz]
    change (prod.lift u a ≫ ((prod.fst ≫ s) * (prod.snd ≫ i))).left = _
    rw [MonObj.comp_mul,prod.lift_fst_assoc,prod.lift_snd_assoc]
  · rw [← Category.assoc,hb]
    exact congrArg (fun w => Over.Hom.left w) (prod.lift_snd u a)

end Q484.JointCrystal
