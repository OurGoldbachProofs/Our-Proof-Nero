import Q484.Spread.GroupExtension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    (b : Spec (.of K) ⟶ Spec (.of K))
    (X : Over (Spec (.of F))) [GrpObj X]
    (a : (baseChange K X).left ≅ (baseChange K X).left)
    (ha : a.hom ≫ (baseChange K X).hom = (baseChange K X).hom ≫ b)
    (T : Over (Spec (.of K)))

def twistPoint (x : schemePoints (baseChange K X) T) :
    schemePoints (baseChange K X) (Over.mk (T.hom ≫ b)) :=
  Additive.ofMul (Over.homMk (x.toMul.left ≫ a.hom)
    (by rw [Category.assoc, ha, ← Category.assoc, Over.w]; rfl))

omit [GrpObj X] in
theorem twistPoint_injective : Function.Injective (twistPoint b X a ha T) := by
  intro x y h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply (cancel_mono a.hom).mp
  exact congrArg (fun z : schemePoints (baseChange K X) (Over.mk (T.hom ≫ b)) =>
    z.toMul.left) h

theorem twistPoint_add (hb : b ≫ fieldSpecMap F K = fieldSpecMap F K)
    (hfst : a.hom ≫ pullback.fst X.hom (fieldSpecMap F K) =
      pullback.fst X.hom (fieldSpecMap F K))
    (x y : schemePoints (baseChange K X) T) :
    twistPoint b X a ha T (x + y) = twistPoint b X a ha T x + twistPoint b X a ha T y := by
  let p := fieldSpecMap F K
  let V := Over.mk (T.hom ≫ b)
  let i : (Over.map p).obj V ⟶ (Over.map p).obj T :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ T.hom ≫ p = (T.hom ≫ b) ≫ p
      rw [Category.id_comp, Category.assoc, show b ≫ p = p from hb])
  have he (z : schemePoints (baseChange K X) T) :
      (baseChangePoints p X V).symm (twistPoint b X a ha T z) =
        restrictPoints X i ((baseChangePoints p X T).symm z) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change (z.toMul.left ≫ a.hom) ≫ pullback.fst X.hom (fieldSpecMap F K) =
      𝟙 _ ≫ z.toMul.left ≫ pullback.fst X.hom (fieldSpecMap F K)
    rw [Category.assoc, hfst, Category.id_comp]
  apply (baseChangePoints p X V).symm.injective
  exact (he (x + y)).trans ((congrArg (restrictPoints X i)
    ((baseChangePoints p X T).symm.map_add' x y)).trans (((restrictPoints X i).map_add' _ _).trans
      ((congrArg₂ (· + ·) (he x).symm (he y).symm).trans
        ((baseChangePoints p X V).symm.map_add' _ _).symm)))

end
end Q484.Spread

