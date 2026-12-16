import Q484.Curve.WeilSplit
import Q484.Rank.BaseGalois

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)

theorem weilSplit_galois [DecidableEq Ω] (W E : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ Epts)
    (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
    [∀ j, IsMonHom (p j)]
    (h : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
      (ambientBase W.variety Ω) p))
    (ht : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : E.pointsOver Ω),
      descentPointMap σ.toRingEquiv.toRingHom (t x) = t (σ • x))
    (hp : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left =
        (p j).left ≫ baseGaloisMap E Ω σ)
    (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5) :
    descentPointMap σ.toRingEquiv.toRingHom (weilSplit W E t p h y j) =
      weilSplit W E t p h (σ • y) (absoluteFive σ j) := by
  rw [weilSplit_apply,weilSplit_apply,ht]
  apply congrArg t
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (galoisArrow σ).left ≫ (baseLift W Ω y ≫ (p j).left) ≫
      pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
    (baseLift W Ω (σ • y) ≫ (p (absoluteFive σ j)).left) ≫
      pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
  rw [baseLift_galois]
  simp only [Category.assoc]
  rw [← Category.assoc (baseGaloisMap W Ω σ),hp,Category.assoc]
  simp only [baseGaloisMap,pullback.lift_fst]

end
end Q484.Curve

