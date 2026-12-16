import Q484.Mixed.ProductScheme

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] (A : AbelianVariety K) (Idx : Type)
  {L : Type} [Field L] [Algebra K L]

/-- The action on the explicit product of point groups is induced by
precomposition on the fiber product over Spec K. -/
theorem productScheme_act (σ : L ≃ₐ[K] L) (p : productPoints A Idx L) :
    productSchemePoints A Idx L (act A Idx σ p) =
      galoisArrow σ ≫ productSchemePoints A Idx L p := by
  change Limits.prod.lift (galoisArrow σ ≫ p.1.toMul)
    (schemeTorusPoints K L Idx (fun i => Units.map σ.toAlgHom.toMonoidHom (p.2.toMul i))) =
    galoisArrow σ ≫ Limits.prod.lift p.1.toMul (schemeTorusPoints K L Idx p.2.toMul)
  apply Limits.prod.hom_ext
  · rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst]
  · rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd]
    exact (schemeTorusPoints_natural K L L Idx σ.toAlgHom p.2.toMul).symm

end Q484.Mixed
