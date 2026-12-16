import Q484.Spread.KernelRebuild
import Q484.Spread.KernelReflect
import Q484.Spread.ConnectedModelKernel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {B : AbelianVariety K} {X : Over (Spec (.of F))} [GrpObj X]
  (E : VectorExtension B) (M : Model X E.total)
  (k : kernelTest F E.degree ⟶ X)
  (hk : (kernelArrow E).left ≫ M.proj = (kernelTestModel F K E.degree).proj ≫ k.left)

theorem coordinates_up {n : ℕ} (T : Over (Spec (.of F))) (v : Fin n → Γ(T.left, ⊤)) :
    coordinates ((Over.pullback (fieldSpecMap F K)).map ((coordinateEquiv T n).symm v) ≫
      (kernelTestModel F K n).overIso.inv) =
        fun i => (pullback.fst T.hom (fieldSpecMap F K)).appTop (v i) := by
  let R := kernelTestModel F K n
  let a := (coordinateEquiv T n).symm v
  let u := (Over.pullback (fieldSpecMap F K)).map a ≫ R.overIso.inv
  have h : u.left ≫ R.proj = pullback.fst T.hom (fieldSpecMap F K) ≫ a.left := by
    have hu : u ≫ R.overIso.hom = (Over.pullback (fieldSpecMap F K)).map a := by
      simp [u]
    change u.left ≫ R.overIso.hom.left ≫ pullback.fst _ _ = _
    rw [← Category.assoc, ← Over.comp_left, hu]
    exact pullback.lift_fst _ _ _
  funext i
  change u.left.appTop (kernelVars K n i) = _
  rw [← kernelTestModel_vars F K n i]
  have hh := congrArg (fun b => Scheme.Hom.appTop b (kernelVars F n i)) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hh
  refine hh.trans ?_
  exact congrArg (pullback.fst T.hom (fieldSpecMap F K)).appTop
    (congrFun ((coordinateEquiv T n).apply_symm_apply v) i)

include hk in
theorem kernelValue_up (T : Over (Spec (.of F))) (v : Fin E.degree → Γ(T.left, ⊤)) :
    (Over.pullback (fieldSpecMap F K)).map (kernelValue k T v).toMul =
      (E.kernel (baseChange K T) (fun i =>
        (pullback.fst T.hom (fieldSpecMap F K)).appTop (v i))).toMul ≫ M.overIso.hom := by
  let R := kernelTestModel F K E.degree
  have h : (Over.pullback (fieldSpecMap F K)).map k =
      R.overIso.inv ≫ kernelArrow E ≫ M.overIso.hom := by
    rw [← M.overIso_map R _ _ hk, Iso.inv_hom_id_assoc]
  change (Over.pullback (fieldSpecMap F K)).map
    ((coordinateEquiv T E.degree).symm v ≫ k) = _
  rw [Functor.map_comp, h, ← Category.assoc, ← Category.assoc, kernelArrow_comp,
    coordinates_up]

include hk in
theorem kernelValue_add [IsMonHom M.overIso.hom]
    (T : Over (Spec (.of F))) (v w : Fin E.degree → Γ(T.left, ⊤)) :
    kernelValue k T (v + w) = kernelValue k T v + kernelValue k T w := by
  apply Additive.toMul.injective
  change (kernelValue k T (v + w)).toMul = (kernelValue k T v).toMul * (kernelValue k T w).toMul
  apply Model.field_pullback_injective (K := K) T
  rw [Functor.map_mul, kernelValue_up E M k hk, kernelValue_up E M k hk,
    kernelValue_up E M k hk, ← MonObj.mul_comp]
  have hv : (fun i => (pullback.fst T.hom (fieldSpecMap F K)).appTop ((v + w) i)) =
      (fun i => (pullback.fst T.hom (fieldSpecMap F K)).appTop (v i)) +
      (fun i => (pullback.fst T.hom (fieldSpecMap F K)).appTop (w i)) := by
    funext i
    exact map_add _ _ _
  rw [hv, map_add (E.kernel (baseChange K T))]
  rfl

end
end Q484.Spread
