import Q484.Curve.ExtendedEnd

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

theorem extendedPoints_naturality (A W : AbelianVariety ℚ)
    (i : A.variety ⟶ W.variety) [IsMonHom i]
    (x : schemePoints (ambientBase A.variety Ω) (fieldSource Ω)) :
    extendedPoints W (mapFieldPoints i ((extendedPoints A).symm x)) =
      Additive.ofMul (x.toMul ≫ (Over.pullback (fieldSpecMap ℚ Ω)).map i) := by
  apply (extendedPoints W).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  let g := (Over.pullback (fieldSpecMap ℚ Ω)).map i
  change (x.toMul.left ≫ pullback.fst _ _) ≫ i.left =
    (x.toMul.left ≫ g.left) ≫ pullback.fst _ _
  have hfst : g.left ≫ pullback.fst W.variety.hom (fieldSpecMap ℚ Ω) =
      pullback.fst A.variety.hom (fieldSpecMap ℚ Ω) ≫ i.left := by
    exact pullback.lift_fst _ _ _
  rw [Category.assoc,Category.assoc,hfst]

end
end Q484.Curve
