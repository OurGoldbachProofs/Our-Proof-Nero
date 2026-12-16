import Q484.Mixed.Natural

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry Q484.Mixed
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K)

private def cdBase : A.variety ⟶ algebraSpec K K :=
  Over.homMk A.variety.hom (by
    change A.variety.hom ≫ Spec.map (𝟙 (CommRingCat.of K)) = A.variety.hom
    rw [Spec.map_id, Category.comp_id])

/-- Include the abelian factor at the identity of the torus. -/
def cdInclude : A.variety ⟶ productScheme A Unit :=
  Limits.prod.lift (𝟙 A.variety) (cdBase A ≫ schemeTorusPoints K K Unit 1)

theorem cdInclude_points (Ω : Type) [Field Ω] [Algebra K Ω] (y : A.pointsOver Ω) :
    y.toMul ≫ cdInclude A = productSchemePoints A Unit Ω (y, 0) := by
  let φ : K →ₐ[K] Ω := Algebra.ofId K Ω
  have hy : y.toMul ≫ cdBase A = algebraSpecPoint K K Ω φ := by
    apply Over.OverMorphism.ext
    exact Over.w y.toMul
  change y.toMul ≫ Limits.prod.lift (𝟙 A.variety)
    (cdBase A ≫ schemeTorusPoints K K Unit 1) =
    Limits.prod.lift y.toMul (schemeTorusPoints K Ω Unit 1)
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst, Category.comp_id]
  · rw [Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd,
      ← Category.assoc, hy, schemeTorusPoints_natural]
    exact congrArg (schemeTorusPoints K Ω Unit)
      (funext fun _ => map_one (Units.map φ.toMonoidHom))

end
end Q484.Readout
