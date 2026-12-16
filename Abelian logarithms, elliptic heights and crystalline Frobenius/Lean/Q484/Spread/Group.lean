import Q484.Spread.Model
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread
open Q484.Geometry
noncomputable section

private theorem pullback_point_mul {S T : Scheme} (f : T ⟶ S)
    (U : Over T) (X : Over S) [GrpObj X]
    (y z : U ⟶ (Over.pullback f).obj X) :
    ((Over.mapPullbackAdj f).homEquiv U X).symm (y * z) =
      ((Over.mapPullbackAdj f).homEquiv U X).symm y *
      ((Over.mapPullbackAdj f).homEquiv U X).symm z := by
  have hm (a b : (Over.map f).obj U ⟶ X) :
      (Over.mapPullbackAdj f).homEquiv U X (a * b) =
      (Over.mapPullbackAdj f).homEquiv U X a *
      (Over.mapPullbackAdj f).homEquiv U X b := by
    simp only [Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  apply ((Over.mapPullbackAdj f).homEquiv U X).injective
  rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (X : Over (Spec (.of F)))

abbrev baseChange := (Over.pullback (fieldSpecMap F K)).obj X

def baseChangeModel : Model X (baseChange K X) where
  iso := Iso.refl _
  structural := Category.id_comp _

variable [GrpObj X]

def baseChangeGroup : GrpObj (baseChange K X) := Functor.grpObjObj

theorem baseChangeComm [IsCommMonObj X] : IsCommMonObj (baseChange K X) :=
  by unfold baseChange; infer_instance

theorem baseChange_respectsAdd : (baseChangeModel K X).respectsAdd := by
  intro y z
  have h := pullback_point_mul (fieldSpecMap F K) (fieldSource K) X y.toMul z.toMul
  let i : Over.mk (fieldSpecMap F K) ⟶ (Over.map (fieldSpecMap F K)).obj (fieldSource K) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ 𝟙 _ ≫ fieldSpecMap F K = fieldSpecMap F K
      rw [Category.id_comp, Category.id_comp])
  have hd (t : fieldSource K ⟶ baseChange K X) :
      (baseChangeModel K X).down t =
        i ≫ ((Over.mapPullbackAdj (fieldSpecMap F K)).homEquiv (fieldSource K) X).symm t := by
    apply Over.OverMorphism.ext
    change t.left ≫ 𝟙 _ ≫ pullback.fst X.hom (fieldSpecMap F K) =
      𝟙 _ ≫ t.left ≫ pullback.fst X.hom (fieldSpecMap F K)
    rw [Category.id_comp, Category.id_comp]
  change (baseChangeModel K X).down (y.toMul * z.toMul) =
    (baseChangeModel K X).down y.toMul * (baseChangeModel K X).down z.toMul
  rw [hd, hd, hd, h, MonObj.comp_mul]

end
end Q484.Spread
