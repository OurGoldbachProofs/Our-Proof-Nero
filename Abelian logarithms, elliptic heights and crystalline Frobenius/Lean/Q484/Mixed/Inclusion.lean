import Q484.Mixed.ProductScheme

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K) (T : Type)
  {L : Type} [Field L] [Algebra K L]

private def toBase : A.variety ⟶ algebraSpec K K :=
  Over.homMk A.variety.hom (by
    change A.variety.hom ≫ Spec.map (𝟙 (CommRingCat.of K)) = A.variety.hom
    rw [Spec.map_id, Category.comp_id])

def inclA : A.variety ⟶ productScheme A T :=
  Limits.prod.lift (𝟙 _) (toBase A ≫ schemeTorusPoints K K T 1)

def inclT : schemeTorus K T ⟶ productScheme A T :=
  Limits.prod.lift 1 (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
theorem inclA_point (x : A.pointsOver L) :
    x.toMul ≫ inclA A T = productSchemePoints A T L (x, 0) := by
  have h : x.toMul ≫ toBase A = algebraSpecPoint K K L (Algebra.ofId K L) := by
    apply Over.OverMorphism.ext
    exact Over.w x.toMul
  have hunit : (fun i : T => Units.map (Algebra.ofId K L).toMonoidHom
      ((1 : T → Kˣ) i)) = (1 : T → Lˣ) := by
    funext i
    exact map_one (Units.map (Algebra.ofId K L).toMonoidHom)
  change x.toMul ≫ Limits.prod.lift (𝟙 _) (toBase A ≫ schemeTorusPoints K K T 1) =
    Limits.prod.lift x.toMul (schemeTorusPoints K L T 1)
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Category.comp_id, Limits.prod.lift_fst]
  · rw [Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd,
      ← Category.assoc, h, schemeTorusPoints_natural, hunit]

set_option backward.isDefEq.respectTransparency false in
theorem inclT_point (x : T → Lˣ) :
    schemeTorusPoints K L T x ≫ inclT A T =
      productSchemePoints A T L (0, Additive.ofMul x) := by
  change schemeTorusPoints K L T x ≫ Limits.prod.lift (1 : schemeTorus K T ⟶ A.variety)
    (𝟙 _) = Limits.prod.lift (1 : algebraSpec K L ⟶ A.variety) (schemeTorusPoints K L T x)
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst]
    exact MonObj.comp_one (M := A.variety) _
  · rw [Category.assoc, Limits.prod.lift_snd, Category.comp_id, Limits.prod.lift_snd]

end
end Q484.Mixed
