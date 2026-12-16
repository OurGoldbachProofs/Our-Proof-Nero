import Q484.Mixed.Proper
import Q484.Mixed.SchemeTorus
import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] (A : AbelianVariety K) [IsIntegral A.variety.left]
    (T : Type) (g : A.variety ⟶ schemeTorus K T)

/-- All test points of the same source have the same image. -/
theorem fromProper_const {S : Over (Spec (.of K))} (x y : S ⟶ A.variety) :
    x ≫ g = y ≫ g := by
  let e := (0 : A.points).toMul
  haveI : IsAffine (schemeTorus K T).left := by
    change IsAffine (Spec (CommRingCat.of (torusRing K T)))
    infer_instance
  have he : e.left ≫ A.variety.hom = 𝟙 _ := Over.w e
  have h := proper_to_affine A.variety.hom e.left he g.left
  apply Over.OverMorphism.ext
  change x.left ≫ g.left = y.left ≫ g.left
  rw [h, ← Category.assoc, ← Category.assoc y.left, Over.w x, Over.w y]

/-- The off-diagonal block from the abelian variety to the torus is zero. -/
theorem fromProper_zero (f : A.points →+ Additive (T → Kˣ))
    (hf : ∀ x : A.points, fieldPointArrow K K ≫ x.toMul ≫ g =
      schemeTorusPoints K K T (f x).toMul) : f = 0 := by
  apply DFunLike.ext
  intro x
  change f x = 0
  rw [← map_zero f]
  apply Additive.toMul.injective
  apply (schemeTorusPoints K K T).injective
  rw [← hf, ← hf, fromProper_const A T g x.toMul (0 : A.points).toMul]

theorem fromProper_over_zero {L : Type} [Field L] [Algebra K L]
    (f : A.pointsOver L →+ Additive (T → Lˣ))
    (hf : ∀ x : A.pointsOver L, x.toMul ≫ g =
      schemeTorusPoints K L T (f x).toMul) : f = 0 := by
  apply DFunLike.ext
  intro x
  change f x = 0
  rw [← map_zero f]
  apply Additive.toMul.injective
  apply (schemeTorusPoints K L T).injective
  rw [← hf, ← hf]
  exact fromProper_const A T g _ _

end Q484.Mixed
