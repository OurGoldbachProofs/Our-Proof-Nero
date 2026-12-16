import Q484.Curve.ExtendedEnd

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq Ω] (W E : AbelianVariety ℚ)
  (t : E.pointsOver Ω ≃+ Epts)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
  [∀ j, IsMonHom (p j)]
  (h : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
    (ambientBase W.variety Ω) p))

include h in
def weilSplit : W.pointsOver Ω ≃+ (Fin 5 → Epts) := by
  let e := (extendedPoints E).symm.trans t
  let d : schemePoints (ambientBase W.variety Ω) (fieldSource Ω) ≃+ (Fin 5 → Epts) :=
    { toFun := fun x j => e (Additive.ofMul (x.toMul ≫ p j))
      invFun := fun y => Additive.ofMul (Fan.IsLimit.lift h (fun i => (e.symm (y i)).toMul))
      left_inv := by
        intro x
        apply Additive.toMul.injective
        apply Fan.IsLimit.hom_ext h
        intro j
        exact (Fan.IsLimit.fac h
          (fun i => (e.symm (e (Additive.ofMul (x.toMul ≫ p i)))).toMul) j).trans
          (congrArg Additive.toMul (e.symm_apply_apply _))
      right_inv := by
        intro y
        funext j
        exact (congrArg (fun a => e (Additive.ofMul a))
          (Fan.IsLimit.fac h (fun i => (e.symm (y i)).toMul) j)).trans (e.apply_symm_apply _)
      map_add' := by
        intro x y
        funext j
        exact (congrArg (fun a => e (Additive.ofMul a))
          (MonObj.mul_comp x.toMul y.toMul (p j))).trans
          (map_add e (Additive.ofMul (x.toMul ≫ p j)) (Additive.ofMul (y.toMul ≫ p j))) }
  exact (extendedPoints W).trans d

theorem weilSplit_apply (y : W.pointsOver Ω) (j : Fin 5) :
    weilSplit W E t p h y j =
      t ((extendedPoints E).symm (Additive.ofMul (((extendedPoints W) y).toMul ≫ p j))) := rfl

theorem extendedMapPoints (f : W.variety ⟶ E.variety) [IsMonHom f] (y : W.pointsOver Ω) :
    (extendedPoints E).symm (Additive.ofMul (((extendedPoints W) y).toMul ≫
      (Over.pullback (fieldSpecMap ℚ Ω)).map f)) = mapFieldPoints f y := by
  let g := (Over.pullback (fieldSpecMap ℚ Ω)).map f
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((ambientBasePoint y.toMul).left ≫ g.left) ≫ pullback.fst _ _ = y.toMul.left ≫ f.left
  have hfst : g.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      pullback.fst W.variety.hom (fieldSpecMap ℚ Ω) ≫ f.left := by
    exact pullback.lift_fst _ _ _
  rw [Category.assoc,hfst,← Category.assoc,ambientBasePoint_fst]

theorem weilSplit_sum (f : W.variety ⟶ E.variety) [IsMonHom f]
    (hf : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, p j) (y : W.pointsOver Ω) :
    t (mapFieldPoints f y) = ∑ j, weilSplit W E t p h y j := by
  rw [← extendedMapPoints W E f y,hf]
  change t ((extendedPoints E).symm
    (restrictPoints (ambientBase E.variety Ω) ((extendedPoints W) y).toMul
      (Additive.ofMul (∏ j, p j)))) = _
  simp only [ofMul_prod,map_sum,weilSplit_apply]
  rfl

end
end Q484.Curve

