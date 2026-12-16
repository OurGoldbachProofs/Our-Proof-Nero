import Q484.JointCrystal.CurveComparisonPoints
import Q484.JointCrystal.CurveFieldTorus

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.Height

variable {L : Type} [Field L] {A T : Over (Spec (.of L))}
  [GrpObj A] [IsCommMonObj A] [GrpObj T] [IsCommMonObj T]
  [GrpObj (A ⨯ T)] [IsCommMonObj (A ⨯ T)]
  [IsMonHom (prod.fst : A ⨯ T ⟶ A)] [IsMonHom (prod.snd : A ⨯ T ⟶ T)]

noncomputable def curveProductPoints :
    fieldRows (A ⨯ T) L ≃+ (fieldRows A L × fieldRows T L) where
  toFun x := (mapFieldPoints prod.fst x,mapFieldPoints prod.snd x)
  invFun y := Additive.ofMul (prod.lift y.1.toMul y.2.toMul)
  left_inv x := by
    apply Additive.toMul.injective
    apply prod.hom_ext
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
  right_inv y := by
    apply Prod.ext
    · apply Additive.toMul.injective
      exact prod.lift_fst y.1.toMul y.2.toMul
    · apply Additive.toMul.injective
      exact prod.lift_snd y.1.toMul y.2.toMul
  map_add' x y := Prod.ext (map_add (mapFieldPoints prod.fst) x y)
    (map_add (mapFieldPoints prod.snd) x y)

end Q484.JointCrystal

