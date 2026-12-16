import Q484.Geometry.MonHom
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
variable {L : Type} [Field L] (A T : Over (Spec (.of L)))
    [GrpObj A] [GrpObj T] [GrpObj (A ⨯ T)]
    [IsMonHom (prod.fst : A ⨯ T ⟶ A)] [IsMonHom (prod.snd : A ⨯ T ⟶ T)]

theorem curve_product_mono : Mono (prod.lift (1 : T ⟶ A) (𝟙 T)) where
  right_cancellation := by
    intro U f g h
    have eq := congrArg (fun z : U ⟶ A ⨯ T => z ≫ prod.snd) h
    simpa only [Category.assoc,prod.lift_snd,Category.comp_id] using eq

theorem curve_product_inc_hom : IsMonHom (prod.lift (1 : T ⟶ A) (𝟙 T)) := by
  apply isMonHom_of_additive
  intro U x y
  change (x.toMul * y.toMul) ≫ prod.lift (1 : T ⟶ A) (𝟙 T) =
    (x.toMul ≫ prod.lift (1 : T ⟶ A) (𝟙 T)) * (y.toMul ≫ prod.lift (1 : T ⟶ A) (𝟙 T))
  apply prod.hom_ext
  · rw [MonObj.mul_comp _ _ (prod.fst : A ⨯ T ⟶ A)]
    simp only [Category.assoc,prod.lift_fst,MonObj.comp_one,one_mul]
  · rw [MonObj.mul_comp _ _ (prod.snd : A ⨯ T ⟶ T)]
    simp only [Category.assoc,prod.lift_snd,Category.comp_id]

theorem curve_product_exact (U : Over (Spec (.of L))) (z : U ⟶ A ⨯ T)
    (hz : z ≫ prod.fst = 1) :
    ∃ w, w ≫ prod.lift (1 : T ⟶ A) (𝟙 T) = z := by
  refine ⟨z ≫ prod.snd,?_⟩
  apply prod.hom_ext
  · rw [Category.assoc,prod.lift_fst,MonObj.comp_one,hz]
  · rw [Category.assoc,prod.lift_snd,Category.comp_id]

end Q484.JointCrystal

