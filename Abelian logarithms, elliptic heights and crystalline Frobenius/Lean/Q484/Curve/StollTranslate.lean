import Q484.Rank.ExtensionDerivative
import Q484.Local.InvariantBase

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem stollTranslate {k : Type} [Field k] (C : Over (Spec (.of k)))
    (x : fieldSource k ⟶ C) (A : AbelianVariety k) (f : C ⟶ A.variety) :
    ∃ F : C ⟶ A.variety, x ≫ F = A.origin ∧
      (∀ (L : Type) [Field L] [Algebra k L] (y : Over.mk (fieldSpecMap k L) ⟶ C),
        y ≫ F = (y ≫ f) / (fieldPointArrow k L ≫ x ≫ f)) ∧
      ∀ v : lieSpace C x, invariantTangent v ≫ F =
        (invariantTangent v ≫ f) / (invariantTangent (0 : lieSpace C x) ≫ f) := by
  let s : C ⟶ fieldSource k := Over.homMk C.hom (Category.comp_id _)
  refine ⟨f / (s ≫ x ≫ f),?_,?_,?_⟩
  · have h : x ≫ s = 𝟙 _ := Over.OverMorphism.ext (Over.w x)
    change _ = (1 : fieldSource k ⟶ A.variety)
    rw [GrpObj.comp_div,← Category.assoc,h,Category.id_comp,div_eq_mul_inv,mul_inv_cancel]
  · intro L _ _ y
    have h : y ≫ s = fieldPointArrow k L := Over.OverMorphism.ext (Over.w y)
    rw [GrpObj.comp_div,← Category.assoc,h]
  · intro v
    have h : invariantTangent v ≫ s ≫ x = invariantTangent (0 : lieSpace C x) := by
      rw [← Category.assoc]
      apply Over.OverMorphism.ext
      change (tangentPoint v ≫ C.hom) ≫ x.left = tangentPoint (0 : lieSpace C x)
      rw [tangentPoint_base]
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ x.left = _
      rw [← stalk_to_point x,← Spec.map_comp_assoc]
      rfl
    rw [GrpObj.comp_div,← Category.assoc s x f,← Category.assoc,h]

end Q484.Curve
