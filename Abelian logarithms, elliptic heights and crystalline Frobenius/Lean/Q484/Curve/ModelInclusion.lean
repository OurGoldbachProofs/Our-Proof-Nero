import Q484.Curve.MixedModel

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom]

def modelInclusion : B.points →+ A.points :=
  (modelPointEquiv A B e).symm.toAddMonoidHom.comp
    (restrictPoints B.variety (fieldPointArrow k F))

theorem modelInclusion_injective : Function.Injective (modelInclusion A B e) :=
  (modelPointEquiv A B e).symm.injective.comp (fieldPoints_injective k F B.variety)

theorem modelInclusion_apply (x : B.points) :
    (modelPointEquiv A B e (modelInclusion A B e x)).toMul = fieldPointArrow k F ≫ x.toMul := by
  unfold modelInclusion
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl

variable (A' : AbelianVariety F) (B' : AbelianVariety k)
  (e' : A'.variety ≅ ambientBase B'.variety F) [IsMonHom e'.hom]

set_option maxHeartbeats 1200000 in
theorem modelInclusion_natural (f : A.variety ⟶ A'.variety)
    (g : B.variety ⟶ B'.variety)
    (sq : f ≫ e'.hom = e.hom ≫ (Over.pullback (fieldSpecMap k F)).map g)
    (x : B.points) :
    (modelInclusion A B e x).toMul ≫ f =
      (modelInclusion A' B' e' (Additive.ofMul (x.toMul ≫ g))).toMul := by
  apply (cancel_mono e'.hom).mp
  rw [Category.assoc, sq, ← Category.assoc]
  have h (z : B.points) : (modelInclusion A B e z).toMul ≫ e.hom =
      ambientBasePoint (fieldPointArrow k F ≫ z.toMul) := by
    change (ambientBasePoint (fieldPointArrow k F ≫ z.toMul) ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [h]
  change _ = (ambientBasePoint (fieldPointArrow k F ≫ x.toMul ≫ g) ≫ e'.inv) ≫ e'.hom
  rw [Category.assoc, e'.inv_hom_id, Category.comp_id]
  apply (ambientPointEquiv B'.variety F).symm.injective
  change ambientForgetPoint _ = ambientForgetPoint (ambientBasePoint _)
  rw [show ambientForgetPoint (ambientBasePoint (fieldPointArrow k F ≫ x.toMul ≫ g)) =
    fieldPointArrow k F ≫ x.toMul ≫ g from (ambientPointEquiv B'.variety F).left_inv _]
  apply Over.OverMorphism.ext
  change ((ambientBasePoint (fieldPointArrow k F ≫ x.toMul)).left ≫
    ((Over.pullback (fieldSpecMap k F)).map g).left) ≫ pullback.fst _ _ =
      (fieldPointArrow k F).left ≫ x.toMul.left ≫ g.left
  rw [Category.assoc, show ((Over.pullback (fieldSpecMap k F)).map g).left ≫
    pullback.fst B'.variety.hom (fieldSpecMap k F) =
    pullback.fst B.variety.hom (fieldSpecMap k F) ≫ g.left from pullback.lift_fst _ _ _,
    ← Category.assoc, ambientBasePoint_fst]
  rfl

end
end Q484.Curve
