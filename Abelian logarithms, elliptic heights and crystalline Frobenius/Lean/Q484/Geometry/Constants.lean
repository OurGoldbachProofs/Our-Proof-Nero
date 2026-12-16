import Q484.Geometry.Lie

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry.Lie

universe u

/-- Pulling a constant germ back over the base field preserves its value. -/
theorem stalkMap_constants {K : Type u} [Field K]
    {X Y : Over (Spec (.of K))} (f : X ⟶ Y) (x : fieldSource K ⟶ X) (k : K) :
    f.left.stalkMap (pointSupport X x) (constants Y (x ≫ f) k) =
      constants X x k := by
  let s := (Scheme.ΓSpecIso (.of K)).inv k
  change f.left.stalkMap (pointSupport X x)
    (Y.left.presheaf.germ ⊤ (f.left (pointSupport X x)) trivial (Y.hom.appTop s)) =
    X.left.presheaf.germ ⊤ (pointSupport X x) trivial (X.hom.appTop s)
  refine (f.left.germ_stalkMap_apply ⊤ (pointSupport X x) trivial (Y.hom.appTop s)).trans ?_
  have h : Y.hom.appTop ≫ f.left.appTop = X.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w f]
  exact congrArg (X.left.presheaf.germ ⊤ (pointSupport X x) trivial)
    (ConcreteCategory.congr_hom h s)

end Q484.Geometry.Lie
