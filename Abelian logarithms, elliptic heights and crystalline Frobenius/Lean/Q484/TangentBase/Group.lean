import Q484.Geometry.BasePoints
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Geometry
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} [GrpObj A]

instance ambientBaseGrpObj : GrpObj (ambientBase A L) :=
  (inferInstance : GrpObj ((Over.pullback (fieldSpecMap K L)).obj A))

instance ambientBaseComm [IsCommMonObj A] : IsCommMonObj (ambientBase A L) :=
  (inferInstance : IsCommMonObj ((Over.pullback (fieldSpecMap K L)).obj A))

theorem ambientForgetPoint_mul (y z : fieldSource L ⟶ ambientBase A L) :
    ambientForgetPoint (y * z) = ambientForgetPoint y * ambientForgetPoint z := by
  let i : Over.mk (fieldSpecMap K L) ⟶ (Over.map (fieldSpecMap K L)).obj (fieldSource L) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ 𝟙 _ ≫ fieldSpecMap K L = fieldSpecMap K L
      rw [Category.id_comp, Category.id_comp])
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (fieldSource L) A
  have hd (t : fieldSource L ⟶ ambientBase A L) :
      ambientForgetPoint t = i ≫ e.symm t := by
    apply Over.OverMorphism.ext
    change t.left ≫ pullback.fst A.hom (fieldSpecMap K L) =
      𝟙 _ ≫ t.left ≫ pullback.fst A.hom (fieldSpecMap K L)
    rw [Category.id_comp]
  have hm (a b : (Over.map (fieldSpecMap K L)).obj (fieldSource L) ⟶ A) :
      e (a * b) = e a * e b := by
    simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  have hs : e.symm (y * z) = e.symm y * e.symm z := by
    apply e.injective
    rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hd, hd, hd, hs, MonObj.comp_mul]

theorem ambientBasePoint_mul (x y : Over.mk (fieldSpecMap K L) ⟶ A) :
    ambientBasePoint (x * y) = ambientBasePoint x * ambientBasePoint y := by
  apply (ambientPointEquiv A L).symm.injective
  change ambientForgetPoint (ambientBasePoint (x * y)) =
    ambientForgetPoint (ambientBasePoint x * ambientBasePoint y)
  have h (t : Over.mk (fieldSpecMap K L) ⟶ A) :
      ambientForgetPoint (ambientBasePoint t) = t :=
    (ambientPointEquiv A L).left_inv t
  rw [ambientForgetPoint_mul, h, h, h]

end
end Q484.Geometry
