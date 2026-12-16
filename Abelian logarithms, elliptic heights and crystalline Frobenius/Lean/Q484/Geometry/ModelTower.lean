import Q484.Spread.Model

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace Q484.Spread.Model
open Q484.Geometry
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y)

theorem towerSpec_comp (F K L : Type) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    fieldSpecMap K L ≫ fieldSpecMap F K = fieldSpecMap F L := by
  unfold fieldSpecMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact (IsScalarTower.algebraMap_apply F K L a).symm

def towerDown (y : Over.mk (fieldSpecMap K L) ⟶ Y) :
    Over.mk (fieldSpecMap F L) ⟶ X :=
  Over.homMk (y.left ≫ M.proj) (by
    rw [Category.assoc, M.comm, ← Category.assoc, Over.w]
    exact towerSpec_comp F K L)

theorem towerCondition (K : Type) [Field K] [Algebra F K] [Algebra K L]
    [IsScalarTower F K L] (x : Over.mk (fieldSpecMap F L) ⟶ X) :
    x.left ≫ X.hom = fieldSpecMap K L ≫ fieldSpecMap F K := by
  rw [Over.w, towerSpec_comp]
  rfl

def towerUp (x : Over.mk (fieldSpecMap F L) ⟶ X) :
    Over.mk (fieldSpecMap K L) ⟶ Y :=
  Over.homMk (pullback.lift x.left (fieldSpecMap K L) (towerCondition K x) ≫ M.iso.inv)
    (by rw [Category.assoc, ← M.structural, Iso.inv_hom_id_assoc, pullback.lift_snd]; rfl)

theorem towerUp_left (x : Over.mk (fieldSpecMap F L) ⟶ X) :
    (M.towerUp x).left =
      pullback.lift x.left (fieldSpecMap K L) (towerCondition K x) ≫ M.iso.inv := rfl

theorem towerUp_proj (x : Over.mk (fieldSpecMap F L) ⟶ X) :
    (M.towerUp x).left ≫ M.proj = x.left := by
  rw [towerUp_left, proj, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

theorem towerUp_down (y : Over.mk (fieldSpecMap K L) ⟶ Y) :
    M.towerUp (M.towerDown y) = y := by
  apply Over.OverMorphism.ext
  apply (cancel_mono M.iso.hom).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact M.towerUp_proj (M.towerDown y)
  · rw [Category.assoc, Category.assoc, M.structural, Over.w, Over.w]

theorem towerDown_up (x : Over.mk (fieldSpecMap F L) ⟶ X) :
    M.towerDown (M.towerUp x) = x :=
  Over.OverMorphism.ext (M.towerUp_proj x)

def towerEquiv :
    (Over.mk (fieldSpecMap K L) ⟶ Y) ≃ (Over.mk (fieldSpecMap F L) ⟶ X) where
  toFun := M.towerDown
  invFun := M.towerUp
  left_inv := M.towerUp_down
  right_inv := M.towerDown_up

end
end Q484.Spread.Model
