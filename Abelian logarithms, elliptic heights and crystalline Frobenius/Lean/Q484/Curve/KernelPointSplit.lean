import Q484.Curve.WeilKernel
import Q484.Curve.KernelVariety

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq Ω] (W E : AbelianVariety ℚ)
  (f : W.variety ⟶ E.variety) [IsMonHom f]
  (P : AbelianVariety Ω)
  (iso : pullback (schemeKernel f).hom (fieldSpecMap ℚ Ω) ≅ P.variety.left)
  (hover : iso.hom ≫ P.variety.hom = pullback.snd _ _)
  (s : W.pointsOver Ω ≃+ (Fin 5 → Epts)) (t : E.pointsOver Ω ≃+ Epts)
  (tr : ∀ y : W.pointsOver Ω, t (mapFieldPoints f y) = ∑ j, s y j)

include tr in
def kernelPointSplit :
    (kernelVariety W E f P iso hover).pointsOver Ω ≃+ geometricTrace Epts :=
  weilKernelEquiv W E f s t tr

theorem kernelPointSplit_galois
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (σ : Ω ≃ₐ[ℚ] Ω) (x : (kernelVariety W E f P iso hover).pointsOver Ω)
    (j : Fin 5) :
    descentPointMap σ.toRingEquiv.toRingHom ((kernelPointSplit W E f P iso hover s t tr x).val j) =
      (kernelPointSplit W E f P iso hover s t tr (σ • x)).val (absoluteFive σ j) :=
  weilKernelEquiv_galois W E f s t tr split σ x j

end
end Q484.Curve
