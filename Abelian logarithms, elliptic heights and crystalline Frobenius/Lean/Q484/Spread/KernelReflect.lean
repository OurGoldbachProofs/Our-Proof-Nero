import Q484.Spread.KernelSquare
import Q484.Spread.ReflectSquare
import Q484.Spread.LawMapModel
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {X : Over (Spec (.of F))} [GrpObj X]
  (E : VectorExtension B) (M : Model X E.total) (N : Model A.variety B.variety)
  (p : X ⟶ A.variety)
  (hp : E.projection.left ≫ N.proj = M.proj ≫ p.left)

include hp in
theorem reflectProjection [IsMonHom M.overIso.hom] [IsMonHom N.overIso.hom] :
    IsMonHom p := by
  let D := Over.pullback (fieldSpecMap F K)
  have h : D.map p = M.overIso.inv ≫ E.projection ≫ N.overIso.hom := by
    rw [← N.overIso_map M E.projection p hp, Iso.inv_hom_id_assoc]
  haveI : IsMonHom E.projection := isMonHom_of_additive E.projection E.additive
  haveI : IsMonHom (D.map p) := by rw [h]; infer_instance
  apply isMonHom_of_additive
  intro T x y
  change (x.toMul * y.toMul) ≫ p = (x.toMul ≫ p) * (y.toMul ≫ p)
  apply Model.field_pullback_injective (K := K) T
  rw [Functor.map_comp, Functor.map_mul, Functor.map_mul, Functor.map_comp,
    Functor.map_comp]
  exact MonObj.mul_comp _ _ (D.map p)

include hp in
theorem reflectKernel [IsMonHom N.overIso.hom]
    (R : Model (kernelTest F E.degree) (kernelTest K E.degree))
    (k : kernelTest F E.degree ⟶ X)
    (hk : (kernelArrow E).left ≫ M.proj = R.proj ≫ k.left) :
    IsPullback k (sourceArrow _) p (1 : fieldSource F ⟶ A.variety) := by
  apply reflectSquare K
  refine (kernelSquare E).of_iso R.overIso M.overIso
    (Model.unitModel F K).overIso N.overIso
    (M.overIso_map R _ _ hk).symm ?_ (N.overIso_map M _ _ hp).symm ?_
  · apply (cancel_mono (Model.unitModel F K).overIso.inv).mp
    exact source_unique _ _
  · rw [MonObj.one_comp, Functor.map_one, MonObj.comp_one]

end
end Q484.Spread
