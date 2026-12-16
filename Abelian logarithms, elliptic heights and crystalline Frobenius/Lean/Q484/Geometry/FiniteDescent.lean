import Q484.Spread.Point
import Q484.Geometry.FieldTopology
import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]

/-- After any further scalar extension, an algebraic point still lies in
the image of the points over a finite intermediate field. -/
theorem finite_descent (A : AbelianVariety F) (L : Type u) [Field L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] (x : A.pointsOver K) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      restrictPoints A.variety (fieldTowerArrow F K L) x ∈
        (restrictPoints A.variety (fieldTowerArrow F E L)).range := by
  obtain ⟨E, hE, y, hy, he⟩ := Q484.Spread.exists_finite_point (K := F) (L := K)
    A.variety.hom x.toMul.left (Over.w x.toMul)
  let z : A.pointsOver E := Additive.ofMul (Over.homMk y hy)
  refine ⟨E, hE, z, ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap E L ≫ y = fieldSpecMap K L ≫ x.toMul.left
  have hcomp : fieldSpecMap E L = fieldSpecMap K L ≫ fieldSpecMap E K :=
    (Over.w (fieldTowerArrow E K L)).symm
  rw [hcomp, Category.assoc, he]

end Q484.Geometry.AbelianVariety
