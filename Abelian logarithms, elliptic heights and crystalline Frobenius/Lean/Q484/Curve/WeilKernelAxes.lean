import Q484.Curve.KernelPointSplit
import Q484.Curve.KernelBaseHom
import Q484.Curve.WeilAxes
import Q484.Curve.WeilSplit
import Q484.Curve.AxisCoordinates
import Q484.Curve.ExtendedNaturality

namespace Q484.Curve
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq Ω] (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety) [IsMonHom f]
  (P : AbelianVariety Ω)
  (iso : pullback (schemeKernel f).hom (fieldSpecMap ℚ Ω) ≅ P.variety.left)
  (hover : iso.hom ≫ P.variety.hom = pullback.snd _ _)
  (t : E.pointsOver Ω ≃+ GeoPoints)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
  [∀ j, IsMonHom (p j)]
  (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
    (ambientBase W.variety Ω) p))
  (hf : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, p j)

local notation "A" => (kernelVariety W E f P iso hover)
local notation "s" => (weilSplit W E t p hp)
local notation "e" => (kernelPointSplit W E f P iso hover s t (weilSplit_sum W E t p hp f hf))
local notation "A₀" => ambientBase (schemeKernel f) Ω
local notation "E₀" => ambientBase E.variety Ω
local notation "splitA" => (AddEquiv.trans (AddEquiv.symm (extendedPoints A)) e)
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)

def kernelAxis (j : Fin 5) : E₀ ⟶ A₀ :=
  kernelBaseLift f Ω (weilAxis p hp j) (weilAxis_trace p hp _ hf j)

instance kernelAxis_isMonHom (j : Fin 5) : IsMonHom (kernelAxis W E f p hp hf j) := by
  unfold kernelAxis
  infer_instance

theorem kernelAxis_comp (j i : Fin 5) :
    kernelAxis W E f p hp hf j ≫ kernelBaseι f Ω ≫ p i =
      (if j = i then 𝟙 E₀ else 1) * (if (0 : Fin 5) = i then 𝟙 E₀ else 1)⁻¹ := by
  rw [← Category.assoc,kernelAxis,kernelBaseLift_ι,weilAxis_proj]

set_option maxHeartbeats 1200000 in
theorem kernelProjection_apply (i : Fin 5) (x : schemePoints A₀ (fieldSource Ω)) :
    coordE (Additive.ofMul (x.toMul ≫ kernelBaseι f Ω ≫ p i)) = (splitA x).val i := by
  change t ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ kernelBaseι f Ω ≫ p i))) =
    s (mapFieldPoints (schemeKernelι f) ((extendedPoints A).symm x)) i
  rw [weilSplit_apply, extendedPoints_naturality A W (schemeKernelι f) x]
  rw [← Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
theorem kernelAxis_apply (j : Fin 5) (x : schemePoints E₀ (fieldSource Ω)) :
    splitA (Additive.ofMul (x.toMul ≫ kernelAxis W E f p hp hf j)) =
      tracePair j 0 (coordE x) :=
  axisCoordinates splitA coordE (fun i => kernelBaseι f Ω ≫ p i)
    (kernelAxis W E f p hp hf) (kernelProjection_apply W E f P iso hover t p hp hf)
    (kernelAxis_comp W E f p hp hf) j x

end
end Q484.Curve

