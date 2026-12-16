import Q484.Mixed.SchemeTorus
import Q484.Mixed.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K) (Idx : Type)
  (L : Type) [Field L] [Algebra K L]

/-- The fiber product over the field, in the slice category. -/
abbrev productScheme := Limits.prod A.variety (schemeTorus K Idx)

/-- The concrete additive group used for the orbit calculation consists
exactly of rational points of the product scheme. -/
def productSchemePoints :
    productPoints A Idx L ≃ (algebraSpec K L ⟶ productScheme A Idx) where
  toFun p := Limits.prod.lift p.1.toMul (schemeTorusPoints K L Idx p.2.toMul)
  invFun f := (Additive.ofMul (f ≫ Limits.prod.fst),
    Additive.ofMul ((schemeTorusPoints K L Idx).symm (f ≫ Limits.prod.snd)))
  left_inv p := by
    apply Prod.ext
    · apply Additive.toMul.injective
      exact Limits.prod.lift_fst p.1.toMul (schemeTorusPoints K L Idx p.2.toMul)
    · apply Additive.toMul.injective
      change (schemeTorusPoints K L Idx).symm
        (Limits.prod.lift p.1.toMul (schemeTorusPoints K L Idx p.2.toMul) ≫
          Limits.prod.snd) = p.2.toMul
      rw [Limits.prod.lift_snd, Equiv.symm_apply_apply]
  right_inv f := by
    apply Limits.prod.hom_ext
    · exact Limits.prod.lift_fst _ _
    · change Limits.prod.lift (f ≫ Limits.prod.fst)
        ((schemeTorusPoints K L Idx) ((schemeTorusPoints K L Idx).symm
          (f ≫ Limits.prod.snd))) ≫ Limits.prod.snd = f ≫ Limits.prod.snd
      rw [Limits.prod.lift_snd, Equiv.apply_symm_apply]

end
end Q484.Mixed
