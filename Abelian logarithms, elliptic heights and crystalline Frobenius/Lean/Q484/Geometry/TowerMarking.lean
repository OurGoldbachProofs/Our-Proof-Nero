import Q484.Geometry.ModelTower
import Q484.Geometry.FieldTopology

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Spread.Model
open Q484.Geometry

variable {F K L : Type} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y)

theorem towerDown_fieldPointArrow (x : fieldSource K ⟶ Y) :
    M.towerDown (fieldPointArrow K L ≫ x) = fieldTowerArrow F K L ≫ M.down x := by
  apply Over.OverMorphism.ext
  exact Category.assoc (fieldSpecMap K L) x.left M.proj

variable [GrpObj X] [GrpObj Y]

/-- Transfer multiples taken upstairs by first forming them at the
field of definition. Only additivity on K-points is required. -/
theorem towerDown_marking (h : M.respectsAdd)
    (x : schemePoints Y (fieldSource K)) (n : ℕ) :
    Additive.ofMul (M.towerDown (n • restrictPoints Y (fieldPointArrow K L) x).toMul) =
      restrictPoints X (fieldTowerArrow F K L) (n • M.pointAddEquiv h x) := by
  rw [← map_nsmul, ← map_nsmul]
  exact congrArg Additive.ofMul (M.towerDown_fieldPointArrow (L := L) (n • x).toMul)

/-- Every marked multiple belongs to the image of any set containing
the corresponding multiples over the field of definition. -/
theorem towerUp_marking_mem (h : M.respectsAdd)
    (x : schemePoints Y (fieldSource K)) (n : ℕ)
    {S : Set (schemePoints X (Over.mk (fieldSpecMap F K)))}
    (hn : n • M.pointAddEquiv h x ∈ S) :
    n • restrictPoints Y (fieldPointArrow K L) x ∈
      (fun a => Additive.ofMul (M.towerUp
        (restrictPoints X (fieldTowerArrow F K L) a).toMul)) '' S := by
  refine ⟨n • M.pointAddEquiv h x, hn, ?_⟩
  change Additive.ofMul (M.towerUp
    (restrictPoints X (fieldTowerArrow F K L) (n • M.pointAddEquiv h x)).toMul) = _
  rw [← M.towerDown_marking (L := L) h x n]
  exact congrArg Additive.ofMul (M.towerUp_down
    (n • restrictPoints Y (fieldPointArrow K L) x).toMul)

end Q484.Spread.Model
