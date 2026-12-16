import Q484.Geometry.Points
import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

noncomputable section
universe u
section
variable {S : Scheme.{u}} {A : Over S} [GrpObj A]

/-- Translate the universal point by the pullback of a section. -/
def pointTranslation (x : schemePoints A (Over.mk (𝟙 S))) : A ⟶ A :=
  (restrictPoints A (Over.homMk A.hom (Category.comp_id _)) x +
    Additive.ofMul (𝟙 A)).toMul

def pointNegation (B : Over S) [GrpObj B] : B ⟶ B :=
  (-Additive.ofMul (𝟙 B)).toMul

theorem pointTranslation_apply (x y : schemePoints A (Over.mk (𝟙 S))) :
    y.toMul ≫ pointTranslation x = (x + y).toMul := by
  let p : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)
  have h : y.toMul ≫ p = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact Over.w y.toMul
  change (restrictPoints A y.toMul
    (restrictPoints A p x + Additive.ofMul (𝟙 A))).toMul = _
  rw [map_add]
  have hx : restrictPoints A y.toMul (restrictPoints A p x) = x := by
    apply Additive.toMul.injective
    change y.toMul ≫ (p ≫ x.toMul) = x.toMul
    rw [← Category.assoc, h, Category.id_comp]
  have hy : restrictPoints A y.toMul (Additive.ofMul (𝟙 A)) = y :=
    congrArg Additive.ofMul (Category.comp_id y.toMul)
  rw [hx, hy]

theorem pointNegation_apply {T : Over S} (y : schemePoints A T) :
    y.toMul ≫ pointNegation A = (-y).toMul := by
  change (restrictPoints A y.toMul (-Additive.ofMul (𝟙 A))).toMul = _
  have hy : restrictPoints A y.toMul (Additive.ofMul (𝟙 A)) = y :=
    congrArg Additive.ofMul (Category.comp_id y.toMul)
  rw [map_neg, hy]

end

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [GrpObj A]

def schemePointZariski : TopologicalSpace (schemePoints A (fieldSource K)) :=
  pointZariski A

attribute [local instance] schemePointZariski

theorem pointTranslation_continuous (x : schemePoints A (fieldSource K)) :
    Continuous (fun y : schemePoints A (fieldSource K) => x + y) := by
  have h : (fun y : schemePoints A (fieldSource K) => x + y) =
      fun y => Additive.ofMul (y.toMul ≫ pointTranslation x) := by
    funext y
    exact congrArg Additive.ofMul (pointTranslation_apply x y).symm
  rw [h]
  exact pointZariski_continuous A A (pointTranslation x)

theorem pointNegation_continuous :
    Continuous (fun y : schemePoints A (fieldSource K) => -y) := by
  have h : (fun y : schemePoints A (fieldSource K) => -y) =
      fun y => Additive.ofMul (y.toMul ≫ pointNegation A) := by
    funext y
    exact congrArg Additive.ofMul (pointNegation_apply y).symm
  rw [h]
  exact pointZariski_continuous A A (pointNegation A)

end
end Q484.Geometry
