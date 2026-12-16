import Q484.JointCrystal.CurveChartProduct

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Mixed Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {X G A : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj A]
    (s : X ⟶ G) (i : schemeTorus K Unit ⟶ G) [Mono i]
    (p : G ⟶ A) [IsMonHom p]
    (hi : i ≫ p = 1)
    (ex : ∀ (U : Over (Spec (.of K))) (a : U ⟶ G), a ≫ p = 1 →
      ∃ b : U ⟶ schemeTorus K Unit, b ≫ i = a)

include hi ex in
theorem curveChartPullback :
    IsPullback prod.fst (curveChartProduct s i) (s ≫ p) p := by
  have w : (prod.fst : X ⨯ schemeTorus K Unit ⟶ X) ≫ s ≫ p =
      curveChartProduct s i ≫ p := by
    rw [curveChartProduct,MonObj.mul_comp,Category.assoc,Category.assoc,hi,
      MonObj.comp_one,mul_one]
  have h (c : PullbackCone (s ≫ p) p) :
      ∃ b : c.pt ⟶ schemeTorus K Unit, b ≫ i = c.snd / (c.fst ≫ s) := by
    apply ex
    rw [GrpObj.div_comp,Category.assoc,c.condition,div_eq_mul_inv,mul_inv_cancel]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c => prod.lift c.fst (h c).choose) (fun _ => prod.lift_fst _ _) ?_ ?_)
  · intro c
    rw [curveChartProduct,MonObj.comp_mul,prod.lift_fst_assoc,prod.lift_snd_assoc,
      (h c).choose_spec,mul_comm,div_mul_cancel]
  · intro c m hm hn
    apply prod.hom_ext
    · rw [hm,prod.lift_fst]
    · rw [prod.lift_snd]
      apply (cancel_mono i).mp
      rw [(h c).choose_spec]
      rw [curveChartProduct,MonObj.comp_mul,← Category.assoc,hm,← Category.assoc] at hn
      exact mul_right_cancel ((mul_comm _ _).trans (hn.trans (div_mul_cancel c.snd (c.fst ≫ s)).symm))

include hi ex in
theorem curveChartIsOpen [IsOpenImmersion (s ≫ p).left] :
    IsOpenImmersion (curveChartProduct s i).left := by
  have sq : IsPullback (prod.fst : X ⨯ schemeTorus K Unit ⟶ X).left
      (curveChartProduct s i).left (s ≫ p).left p.left :=
    (Over.forget _).map_isPullback (curveChartPullback s i p hi ex)
  rw [← sq.isoPullback_hom_snd]
  infer_instance

end Q484.JointCrystal
