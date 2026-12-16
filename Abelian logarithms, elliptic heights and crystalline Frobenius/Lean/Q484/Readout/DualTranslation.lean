import Q484.Readout.DualForget
import Q484.Readout.TranslatedSection
import Q484.Local.InvariantBase

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Readout
open Q484.Geometry Q484.Local Q484.TangentBase

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 600000


private theorem comp_translation {S : Scheme.{0}} {Y Z : Over S} [GrpObj Y]
    (t : Z ⟶ Y) (x : schemePoints Y (Over.mk (𝟙 S))) :
    let p : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
    t ≫ pointTranslation x =
      (t ≫ p ≫ x.toMul) * t := by
  let p : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
  change t ≫ ((p ≫ x.toMul) * 𝟙 Y) = (t ≫ p ≫ x.toMul) * t
  rw [MonObj.comp_mul, Category.comp_id]

private theorem tangentPoint_translation_aux {L : Type} [NontriviallyNormedField L] [Algebra K L]
    {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] {o : fieldSource K ⟶ B}
    (x : fieldRows B L)
    (v : lieSpace B o)
    (w : lieSpace (ambientBase B L) (baseOrigin L o))
    (hp : tangentPoint w ≫ baseProj B L =
      Spec.map (CommRingCat.ofHom (dualScalarMap K L)) ≫ tangentPoint v) :
    tangentPoint w ≫ (pointTranslation (ambientAddEquiv B L x)).left ≫
      baseProj B L = (dualTranslate x.toMul (invariantTangent v)).left := by
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (dualFieldSource L) B
  let t := invariantTangent w
  let p : ambientBase B L ⟶ fieldSource L :=
    Over.homMk (ambientBase B L).hom (Category.comp_id _)
  have hconst : e.symm (t ≫ p ≫ ambientBasePoint x.toMul) = dualChartProj K L ≫ x.toMul := by
    apply Over.OverMorphism.ext
    change (t.left ≫ (ambientBase B L).hom ≫ (ambientBasePoint x.toMul).left) ≫
      pullback.fst B.hom (fieldSpecMap K L) = dualProjection L ≫ x.toMul.left
    rw [Category.assoc, Category.assoc, ambientBasePoint_fst, ← Category.assoc, Over.w] <;> rfl
  have ht : e.symm t = dualChartScalar K L ≫ invariantTangent v :=
    by apply Over.OverMorphism.ext; exact hp
  have h : e.symm (t ≫ pointTranslation (ambientAddEquiv B L x)) =
      dualTranslate x.toMul (invariantTangent v) := by
    rw [comp_translation]
    exact (dualForget_mul (B := B) (t ≫ p ≫ ambientBasePoint x.toMul) t).trans
      (congrArg₂ (· * ·) hconst ht)
  rw [← Category.assoc]
  exact congrArg (fun a : dualChartSource K L ⟶ B => a.left) h

theorem tangentPoint_translation (x : fieldRows E.total ℂ)
    (v : lieSpace E.total E.origin)
    (w : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (hp : tangentPoint w ≫ baseProj E.total ℂ =
      Spec.map (CommRingCat.ofHom (dualScalarMap K ℂ)) ≫ tangentPoint v) :
    tangentPoint w ≫ (pointTranslation (ambientAddEquiv E.total ℂ x)).left ≫
      baseProj E.total ℂ = (dualTranslate x.toMul (invariantTangent v)).left := by
  exact tangentPoint_translation_aux (B := E.total) (o := E.origin) x v w hp

end Q484.Readout

