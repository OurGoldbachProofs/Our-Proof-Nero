import Q484.Geometry.SmallChart
import Q484.Geometry.PointContinuity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
  {A : AbelianVariety K} (E : VectorExtension A)

@[instance_reducible] def AbelianVariety.ambientTopology (A : AbelianVariety K) :
    TopologicalSpace (A.pointsOver L) := fieldPointTopology L A.variety

attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

theorem VectorExtension.continuous_project :
    Continuous (E.project (Over.mk (fieldSpecMap K L)) : E.ambientPoints L → A.pointsOver L) :=
  fieldPoint_map_continuous L E.projection

theorem VectorExtension.continuous_negation :
    Continuous (fun y : E.ambientPoints L => -y) := by
  have h : (fun y : E.ambientPoints L => -y) =
      fun y => Additive.ofMul (y.toMul ≫ pointNegation E.total) := by
    funext y
    exact congrArg Additive.ofMul (pointNegation_apply y).symm
  rw [h]
  exact fieldPoint_map_continuous L (pointNegation E.total)

theorem VectorExtension.continuous_translation (x : E.points) :
    Continuous (fun y : E.ambientPoints L =>
      restrictPoints E.total (fieldPointArrow K L) x + y) := by
  have h : (fun y : E.ambientPoints L => restrictPoints E.total (fieldPointArrow K L) x + y) =
      fun y => Additive.ofMul (y.toMul ≫ pointTranslation x) := by
    funext y
    let p : E.total ⟶ fieldSource K := Over.homMk E.total.hom (Category.comp_id _)
    have he : y.toMul ≫ p = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w y.toMul
    change _ = restrictPoints E.total y.toMul (restrictPoints E.total p x + Additive.ofMul (𝟙 E.total))
    rw [map_add]
    have hx : restrictPoints E.total y.toMul (restrictPoints E.total p x) =
        restrictPoints E.total (fieldPointArrow K L) x := by
      apply Additive.toMul.injective
      change y.toMul ≫ (p ≫ x.toMul) = fieldPointArrow K L ≫ x.toMul
      rw [← Category.assoc, he]
    have hy : restrictPoints E.total y.toMul (Additive.ofMul (𝟙 E.total)) = y :=
      congrArg Additive.ofMul (Category.comp_id y.toMul)
    rw [hx,hy]
  rw [h]
  exact fieldPoint_map_continuous L (pointTranslation x)

end
end Q484.Geometry

