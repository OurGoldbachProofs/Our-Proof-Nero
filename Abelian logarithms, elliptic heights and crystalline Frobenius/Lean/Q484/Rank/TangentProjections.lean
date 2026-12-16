import Q484.Spread.ChartProjection
import Q484.Spread.ChartDual

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (π : P.variety ⟶ A.variety) [IsMonHom π]

theorem tangentProjection_origin :
    P.origin.left ≫ π.left = fieldSpecMap ℚ ℚ ≫ A.origin.left := by
  have hi : fieldSpecMap ℚ ℚ = 𝟙 (Spec (.of ℚ)) := by
    change Spec.map (𝟙 (CommRingCat.of ℚ)) = _
    rw [Spec.map_id]
  rw [hi, Category.id_comp]
  exact congrArg (fun u : fieldSource ℚ ⟶ A.variety => u.left)
    (show P.origin ≫ π = A.origin from MonObj.one_comp (X := fieldSource ℚ) π)

private theorem projected_exists (v : lieSpace P.variety P.origin) :
    ∃ w : lieSpace A.variety A.origin, tangentPoint w = tangentPoint v ≫ π.left := by
  apply tangentPoint_exists
  · rw [← Category.assoc, tangentPoint_zero]
    exact congrArg (fun u : fieldSource ℚ ⟶ A.variety => u.left)
      (show P.origin ≫ π = A.origin from MonObj.one_comp (X := fieldSource ℚ) π)
  · rw [Category.assoc, Over.w π]
    exact tangentPoint_base v

private theorem projected_eval (v : lieSpace P.variety P.origin)
    (a : Lie.localRing A.variety A.origin) :
    Lie.eval A.variety A.origin (projected_exists A P π v).choose a =
      Lie.eval P.variety P.origin v
        (localPull (X := A.variety) (Y := P.variety) (e := A.origin) (d := P.origin)
          π.left (tangentProjection_origin A P π) a) := by
  have h := (projected_exists A P π v).choose_spec.trans
    (tangentPoint_proj (X := A.variety) (Y := P.variety) (e := A.origin) (d := P.origin)
      π.left (tangentProjection_origin A P π) v)
  have he := Spec.map_injective
    ((cancel_mono (A.variety.left.fromSpecStalk (pointSupport A.variety A.origin))).mp h)
  exact congrArg (fun f : Lie.localRing A.variety A.origin ⟶ CommRingCat.of (DualNumber ℚ) =>
    (f a).snd) he

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

private theorem proj_ext (v w : lieSpace A.variety A.origin)
    (h : ∀ a, Lie.eval A.variety A.origin v a = Lie.eval A.variety A.origin w a) :
    v = w := by
  unfold lieSpace at v w ⊢
  apply Derivation.ext
  exact h

def tangentProjection : lieSpace P.variety P.origin →ₗ[ℚ] lieSpace A.variety A.origin where
  toFun v := (projected_exists A P π v).choose
  map_add' v w := by
    apply proj_ext A
    intro a
    simp only [projected_eval, map_add, Pi.add_apply]
  map_smul' c v := by
    apply proj_ext A
    intro a
    simp only [RingHom.id_apply, projected_eval, map_smul, Pi.smul_apply]

theorem tangentProjection_eval (v : lieSpace P.variety P.origin)
    (a : Lie.localRing A.variety A.origin) :
    Lie.eval A.variety A.origin (tangentProjection A P π v) a =
      Lie.eval P.variety P.origin v
        (localPull (X := A.variety) (Y := P.variety) (e := A.origin) (d := P.origin)
          π.left (tangentProjection_origin A P π) a) :=
  projected_eval A P π v a

theorem tangentProjection_point (v : lieSpace P.variety P.origin) :
    tangentPoint (tangentProjection A P π v) = tangentPoint v ≫ π.left :=
  (projected_exists A P π v).choose_spec

end
end Q484.Rank
