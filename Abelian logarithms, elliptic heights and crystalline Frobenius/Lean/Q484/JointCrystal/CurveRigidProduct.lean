import Q484.JointCrystal.CurveAffineRigid
import Q484.Curve.MixedExistence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem curve_product_rigid {L : Type} [Field L] (A : AbelianVariety L)
    (T : Over (Spec (.of L))) [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (d : A.variety ⨯ A.variety ⟶ T)
    (h : prod.lift (1 : fieldSource L ⟶ A.variety) (1 : fieldSource L ⟶ A.variety) ≫ d = 1) :
    d = 1 := by
  obtain ⟨P,π,hπ,⟨lim⟩⟩ := Q484.Curve.existsAbelianFamily (fun _ : Bool => A)
  let q := prod.lift (π false) (π true)
  let pair : Bool → (A.variety ⨯ A.variety ⟶ A.variety) :=
    fun i => if i then prod.snd else prod.fst
  let r := Fan.IsLimit.lift lim pair
  have hr : r ≫ q = 𝟙 (A.variety ⨯ A.variety) := by
    apply prod.hom_ext
    · rw [Category.assoc,Category.id_comp]
      unfold q
      rw [prod.lift_fst]
      exact Fan.IsLimit.fac lim pair false
    · rw [Category.assoc,Category.id_comp]
      unfold q
      rw [prod.lift_snd]
      exact Fan.IsLimit.fac lim pair true
  have hq : (1 : fieldSource L ⟶ P.variety) ≫ q =
      prod.lift (1 : fieldSource L ⟶ A.variety) (1 : fieldSource L ⟶ A.variety) := by
    letI : ∀ i, IsMonHom (π i) := hπ
    unfold q
    apply prod.hom_ext
    · rw [Category.assoc,prod.lift_fst,prod.lift_fst,MonObj.one_comp]
    · rw [Category.assoc,prod.lift_snd,prod.lift_snd,MonObj.one_comp]
  have hd := curve_affine_rigid P T (q ≫ d) (by rw [← Category.assoc,hq,h])
  calc
    d = r ≫ q ≫ d := by rw [← Category.assoc,hr,Category.id_comp]
    _ = 1 := by rw [hd,MonObj.comp_one]

end Q484.JointCrystal
