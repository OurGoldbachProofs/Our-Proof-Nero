import Q484.Spread.KernelSquare
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Q484.Projection
open Q484.Geometry Q484.Spread
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {T : Over (Spec (.of K))} (s : T ⟶ E.total)

def torsorMap : T ⊗ kernelTest K E.degree ⟶ E.total :=
  (snd _ _ ≫ kernelArrow E) * (fst _ _ ≫ s)

theorem torsorMap_comp {V : Over (Spec (.of K))} (u : V ⟶ T ⊗ kernelTest K E.degree) :
    u ≫ torsorMap E s =
      ((u ≫ snd _ _) ≫ kernelArrow E) * ((u ≫ fst _ _) ≫ s) := by
  rw [torsorMap, MonObj.comp_mul, Category.assoc, Category.assoc]

variable (b : T ⟶ A.variety) (hs : s ≫ E.projection = b)

include hs in
theorem torsorSquare :
    IsPullback (fst T (kernelTest K E.degree)) (torsorMap E s) b E.projection := by
  have : IsMonHom E.projection := isMonHom_of_additive _ E.additive
  have w : fst T (kernelTest K E.degree) ≫ b = torsorMap E s ≫ E.projection := by
    rw [torsorMap, MonObj.mul_comp, Category.assoc, (kernelSquare E).w,
      MonObj.comp_one, MonObj.comp_one, one_mul, Category.assoc, hs]
  have h (c : PullbackCone b E.projection) :
      ∃ v : c.pt ⟶ kernelTest K E.degree, v ≫ kernelArrow E = c.snd / (c.fst ≫ s) := by
    apply kernelArrow_factor
    rw [GrpObj.div_comp, Category.assoc, hs, c.condition, div_eq_mul_inv, mul_inv_cancel]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c => lift c.fst (h c).choose) (fun _ => lift_fst _ _) ?_ ?_)
  · intro c
    rw [torsorMap_comp, lift_snd, lift_fst, (h c).choose_spec, div_mul_cancel]
  · intro c m hm hn
    apply CartesianMonoidalCategory.hom_ext
    · rw [hm, lift_fst]
    · rw [lift_snd]
      apply kernelArrow_injective E
      rw [(h c).choose_spec]
      rw [torsorMap_comp, hm] at hn
      exact mul_right_cancel (hn.trans (div_mul_cancel c.snd (c.fst ≫ s)).symm)

include hs in
theorem torsorSchemeSquare :
    IsPullback (pullback.fst T.hom (kernelTest K E.degree).hom)
      (torsorMap E s).left b.left E.projection.left :=
  (Over.forget _).map_isPullback (torsorSquare E s b hs)

def torsorIso (h : s ≫ E.projection = b) :
    pullback T.hom (kernelTest K E.degree).hom ≅ pullback b.left E.projection.left :=
  (torsorSchemeSquare E s b h).isoPullback

theorem torsorIso_fst (h : s ≫ E.projection = b) :
    (torsorIso E s b h).hom ≫ pullback.fst b.left E.projection.left =
      pullback.fst T.hom (kernelTest K E.degree).hom :=
  (torsorSchemeSquare E s b h).isoPullback_hom_fst

theorem torsorIso_snd (h : s ≫ E.projection = b) :
    (torsorIso E s b h).hom ≫ pullback.snd b.left E.projection.left =
      (torsorMap E s).left :=
  (torsorSchemeSquare E s b h).isoPullback_hom_snd

theorem selfTorsorSquare :
    IsPullback (pullback.fst E.total.hom (kernelTest K E.degree).hom)
      (torsorMap E (𝟙 E.total)).left E.projection.left E.projection.left :=
  torsorSchemeSquare E _ E.projection (Category.id_comp _)

end
end Q484.Projection
