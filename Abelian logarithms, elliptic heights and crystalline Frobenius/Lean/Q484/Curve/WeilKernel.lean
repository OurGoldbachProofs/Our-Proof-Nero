import Q484.Curve.WeilTrace
import Q484.Curve.SchemeKernel

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq Ω] (W E : AbelianVariety ℚ)
  (f : W.variety ⟶ E.variety) [IsMonHom f]
  (s : W.pointsOver Ω ≃+ (Fin 5 → Epts)) (t : E.pointsOver Ω ≃+ Epts)
  (tr : ∀ y : W.pointsOver Ω, t (mapFieldPoints f y) = ∑ j, s y j)

include tr in
private theorem sumRange :
    ∀ y : W.pointsOver Ω, y ∈ (mapFieldPoints (L := Ω) f).ker.subtype.range ↔
      ∑ j, s y j = 0 := by
  intro y
  rw [AddSubgroup.range_subtype, AddMonoidHom.mem_ker, ← tr, map_eq_zero_iff t t.injective]

def weilKernelEquiv :
    schemePoints (schemeKernel f) (Over.mk (fieldSpecMap ℚ Ω)) ≃+ geometricTrace Epts :=
  (schemeKernelEquiv f Ω).trans (sumKernelCoordinates
    (mapFieldPoints (L := Ω) f).ker.subtype Subtype.val_injective s (sumRange W E f s t tr))

theorem weilKernelEquiv_galois
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (σ : Ω ≃ₐ[ℚ] Ω) (x : schemePoints (schemeKernel f) (Over.mk (fieldSpecMap ℚ Ω)))
    (j : Fin 5) :
    descentPointMap σ.toRingEquiv.toRingHom ((weilKernelEquiv W E f s t tr x).val j) =
      (weilKernelEquiv W E f s t tr (σ • x)).val (absoluteFive σ j) := by
  change descentPointMap _ (s (schemeKernelEquiv f Ω x).val j) =
    s (schemeKernelEquiv f Ω (σ • x)).val _
  rw [schemeKernelEquiv_smul,split]

end
end Q484.Curve
