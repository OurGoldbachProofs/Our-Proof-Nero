import Q484.JointCrystal.CurveDefect
import Q484.JointCrystal.CurveDefectFibre
import Q484.JointCrystal.CurveFibreDescent
import Q484.JointCrystal.CurveFibreSections

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry
variable {L : Type} [Field L] {G Y T A : Over (Spec (.of L))}
    [GrpObj G] [IsCommMonObj G] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [GrpObj A] [IsCommMonObj A]

theorem curve_defect_eval (f : G ⟶ Y) (j : T ⟶ Y) (d : G ⨯ G ⟶ T)
    (hd : d ≫ j = curveDefect f prod.fst prod.snd)
    {U : Over (Spec (.of L))} (x y : U ⟶ G) :
    (prod.lift x y ≫ d) ≫ j = curveDefect f x y := by
  rw [Category.assoc,hd]
  unfold curveDefect
  have h (a b : G ⨯ G ⟶ Y) :
      prod.lift x y ≫ (a / b) = (prod.lift x y ≫ a) / (prod.lift x y ≫ b) :=
    congrArg Additive.toMul (map_sub (restrictPoints Y (prod.lift x y))
      (Additive.ofMul a) (Additive.ofMul b))
  rw [h,← Category.assoc,MonObj.comp_mul,prod.lift_fst,prod.lift_snd,
    MonObj.comp_mul,prod.lift_fst_assoc,prod.lift_snd_assoc]

set_option maxHeartbeats 1500000 in
theorem curve_rigidified_hom (f : G ⟶ Y) (p : G ⟶ A) (r : Y ⟶ A)
    [IsMonHom p] [IsMonHom r] (hf : f ≫ r = p)
    (i : T ⟶ G) [IsMonHom i] (j : T ⟶ Y) [IsMonHom j] [Mono j]
    (src : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ t, t ≫ i = z)
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ t, t ≫ j = z)
    (sections : curveHasSections p)
    (shift : ∀ U (x : U ⟶ G) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ f = (x ≫ f) * (t ≫ j))
    (norm : (1 : fieldSource L ⟶ G) ≫ f = 1)
    (rigid : ∀ δ : A ⨯ A ⟶ T,
      prod.lift (1 : fieldSource L ⟶ A) 1 ≫ δ = 1 → δ = 1) :
    IsMonHom f := by
  obtain ⟨d,hd⟩ := curve_defect f p r j hf dst
  have ev := fun {U : Over (Spec (.of L))} (x y : U ⟶ G) => curve_defect_eval f j d hd x y
  obtain ⟨δ,hδ⟩ := curveFibreDescent p sections d (by
    intro U a b c e ha hb
    apply (cancel_mono j).mp
    rw [ev,ev]
    exact curve_defect_fibre f p i j src shift a b c e ha hb)
  have h0 : prod.lift (1 : fieldSource L ⟶ G) 1 ≫ prod.map p p =
      prod.lift (1 : fieldSource L ⟶ A) 1 := by
    apply prod.hom_ext
    · rw [Category.assoc,prod.map_fst,prod.lift_fst_assoc,MonObj.one_comp,prod.lift_fst]
    · rw [Category.assoc,prod.map_snd,prod.lift_snd_assoc,MonObj.one_comp,prod.lift_snd]
  have h1 : δ = 1 := by
    apply rigid
    rw [← h0,Category.assoc,hδ]
    apply (cancel_mono j).mp
    rw [ev,MonObj.one_comp,curveDefect,one_mul,norm,one_mul,div_eq_mul_inv,mul_inv_cancel]
  apply curve_monHom_of_defect f j d hd
  rw [← hδ,h1,MonObj.comp_one]

end Q484.JointCrystal

