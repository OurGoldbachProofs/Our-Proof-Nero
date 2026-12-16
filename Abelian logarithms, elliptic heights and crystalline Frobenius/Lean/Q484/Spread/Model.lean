import Q484.Spread.Density

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A model of a scheme, with the comparison over the larger field. -/
structure Model (X : Over (Spec (.of F))) (Y : Over (Spec (.of K))) where
  iso : Y.left ≅ pullback X.hom (fieldSpecMap F K)
  structural : iso.hom ≫ pullback.snd _ _ = Y.hom

namespace Model
variable {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  (M : Model X Y)

abbrev proj := M.iso.hom ≫ pullback.fst X.hom (fieldSpecMap F K)

theorem surj : Function.Surjective M.proj := field_projection_surjective M.iso

theorem comm : M.proj ≫ X.hom = Y.hom ≫ fieldSpecMap F K := by
  rw [proj, Category.assoc, pullback.condition, ← Category.assoc, M.structural]

def down (y : fieldSource K ⟶ Y) : Over.mk (fieldSpecMap F K) ⟶ X :=
  Over.homMk (y.left ≫ M.proj) (by
    rw [Category.assoc, M.comm, ← Category.assoc, Over.w]
    exact Category.id_comp _)

def up (x : Over.mk (fieldSpecMap F K) ⟶ X) : fieldSource K ⟶ Y :=
  Over.homMk (pullback.lift x.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl) ≫ M.iso.inv)
    (by rw [Category.assoc, ← M.structural, Iso.inv_hom_id_assoc, pullback.lift_snd]; rfl)

theorem up_proj (x : Over.mk (fieldSpecMap F K) ⟶ X) :
    (M.up x).left ≫ M.proj = x.left := by
  simp only [up, Over.homMk_left, proj, Category.assoc, Iso.inv_hom_id_assoc,
    pullback.lift_fst]

theorem ext {y z : fieldSource K ⟶ Y} (h : y.left ≫ M.proj = z.left ≫ M.proj) :
    y = z := by
  apply Over.OverMorphism.ext
  apply (cancel_mono M.iso.hom).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact h
  · rw [Category.assoc, Category.assoc, M.structural, Over.w, Over.w]

def pointEquiv : (fieldSource K ⟶ Y) ≃ (Over.mk (fieldSpecMap F K) ⟶ X) where
  toFun := M.down
  invFun := M.up
  left_inv y := M.ext (M.up_proj (M.down y))
  right_inv x := Over.OverMorphism.ext (M.up_proj x)

variable [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]

def respectsAdd : Prop :=
  ∀ y z : schemePoints Y (fieldSource K),
    M.down (y + z).toMul =
      (Additive.ofMul (M.down y.toMul) + Additive.ofMul (M.down z.toMul)).toMul

def pointAddEquiv (h : M.respectsAdd) :
    schemePoints Y (fieldSource K) ≃+ schemePoints X (Over.mk (fieldSpecMap F K)) where
  toFun y := Additive.ofMul (M.down y.toMul)
  invFun x := Additive.ofMul (M.up x.toMul)
  left_inv y := congrArg Additive.ofMul (M.pointEquiv.left_inv y.toMul)
  right_inv x := congrArg Additive.ofMul (M.pointEquiv.right_inv x.toMul)
  map_add' y z := congrArg Additive.ofMul (h y z)

def extend (h : M.respectsAdd) :
    schemePoints X (fieldSource F) →+ schemePoints Y (fieldSource K) :=
  (M.pointAddEquiv h).symm.toAddMonoidHom.comp (restrictPoints X (fieldPointArrow F K))

theorem extend_proj (h : M.respectsAdd) (x : schemePoints X (fieldSource F)) :
    (M.extend h x).toMul.left ≫ M.proj = fieldSpecMap F K ≫ x.toMul.left :=
  M.up_proj ((restrictPoints X (fieldPointArrow F K)) x).toMul

theorem extend_injective (h : M.respectsAdd) : Function.Injective (M.extend h) :=
  (M.pointAddEquiv h).symm.injective.comp (fieldPoints_injective F K X)

end Model
end
end Q484.Spread

