import Q484.Curve.TraceEndAction
import Q484.TangentBase.Group

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable (A : AbelianVariety ℚ)

def extendedPoints :
    A.pointsOver Ω ≃+ schemePoints (ambientBase A.variety Ω) (fieldSource Ω) where
  toFun x := Additive.ofMul (ambientBasePoint x.toMul)
  invFun y := Additive.ofMul (ambientForgetPoint y.toMul)
  left_inv x := congrArg Additive.ofMul ((ambientPointEquiv A.variety Ω).left_inv x.toMul)
  right_inv y := congrArg Additive.ofMul ((ambientPointEquiv A.variety Ω).right_inv y.toMul)
  map_add' x y := congrArg Additive.ofMul (ambientBasePoint_mul x.toMul y.toMul)

theorem extendedEnd (f : endRing A Ω) :
    ∃ g : ambientBase A.variety Ω ⟶ ambientBase A.variety Ω, IsMonHom g ∧
      ∀ x : A.pointsOver Ω, (extendedPoints A).symm
        (Additive.ofMul (((extendedPoints A) x).toMul ≫ g)) = f.val x := by
  obtain ⟨h,hh,action⟩ := f.property
  let g := (Over.pullback (fieldSpecMap ℚ Ω)).map h
  refine ⟨g,inferInstance,?_⟩
  intro x
  rw [action]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((ambientBasePoint x.toMul).left ≫ g.left) ≫ pullback.fst _ _ = x.toMul.left ≫ h.left
  have hfst : g.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ Ω) =
      pullback.fst A.variety.hom (fieldSpecMap ℚ Ω) ≫ h.left := by
    exact pullback.lift_fst _ _ _
  rw [Category.assoc,hfst,← Category.assoc,ambientBasePoint_fst]

end
end Q484.Curve
