import Q484.JointCrystal.CurveProductPoints
import Q484.JointCrystal.CurveDivisorFrame
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout

attribute [local instance] curve_multiply_hom
variable {L : Type} [Field L] {G X T : Over (Spec (.of L))}
    [GrpObj G] [IsCommMonObj G] [GrpObj X] [IsCommMonObj X]
    [GrpObj T] [IsCommMonObj T] (A : AbelianVariety L) (N : ℕ)
    [GrpObj (A.variety ⨯ T)] [IsCommMonObj (A.variety ⨯ T)]
    [IsMonHom (prod.fst : A.variety ⨯ T ⟶ A.variety)]
    [IsMonHom (prod.snd : A.variety ⨯ T ⟶ T)]
    (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (e : X ≅ A.variety ⨯ T) [IsMonHom e.hom]
    (b : Additive Lˣ ≃+ fieldRows T L)

noncomputable def curveProductTrivial :
    nPullback N (mapFieldPoints (L := L) p) ≃+ (fieldRows A.variety L × Additive Lˣ) :=
  (curveComparisonPoints A N p u v sq e).trans
    (curveProductPoints.trans ((AddEquiv.refl _).prodCongr b.symm))

theorem curve_product_trivial_base (h : e.hom ≫ prod.fst = v)
    (x : nPullback N (mapFieldPoints (L := L) p)) :
    (curveProductTrivial A N p u v sq e b x).1 = nPullbackPr N (mapFieldPoints p) x :=
  curve_comparison_base A N p u v sq e prod.fst h x

theorem curve_product_trivial_kernel (i : T ⟶ G) [IsMonHom i]
    (h : prod.lift (1 : T ⟶ A.variety) (𝟙 T) ≫ e.inv ≫ u = i)
    (z : Additive Lˣ) :
    ((curveProductTrivial A N p u v sq e b).symm (0,z)).val.2 = mapFieldPoints i (b z) := by
  apply Additive.toMul.injective
  change (prod.lift (1 : Over.mk (fieldSpecMap L L) ⟶ A.variety) (b z).toMul ≫ e.inv) ≫ u =
    (b z).toMul ≫ i
  have hx : (b z).toMul ≫ prod.lift (1 : T ⟶ A.variety) (𝟙 T) =
      prod.lift (1 : Over.mk (fieldSpecMap L L) ⟶ A.variety) (b z).toMul := by
    apply prod.hom_ext
    · rw [Category.assoc,prod.lift_fst,MonObj.comp_one,prod.lift_fst]
    · rw [Category.assoc,prod.lift_snd,Category.comp_id,prod.lift_snd]
  rw [← hx, Category.assoc,Category.assoc,h]

end Q484.JointCrystal

