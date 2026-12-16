import Q484.Curve.SchemeLocalLattice
import Q484.Curve.CompletionProper
import Q484.Curve.IndexTrace

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

/- The elliptic curve has a lattice of rank five at the quintic
completion and rank one over the base. The comparison maps need only
preserve addition since both conclusions are algebraic. -/
set_option maxHeartbeats 1200000 in
theorem localEllipticLattices [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    (E : AbelianVariety ℚ) (chart : E.parameters (Fin 1)) (good : E.goodParameters chart)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C) :
    (∃ l : (Fin 5 → ℤ_[2]) →+ L, Function.Injective l ∧
      traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l) ∧
    (∃ c : (Fin 1 → ℤ_[2]) →+ C, Function.Injective c ∧
      traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) := by
  have hd : Module.finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  let _ : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  constructor
  · exact schemeLocalLattice E chart good
      (fun a b : DescentCompletion => IsUltrametricDist.norm_add_le_max a b) hd e₅
  · exact schemeLocalLattice E chart good
      (fun a b : ℚ_[2] => IsUltrametricDist.norm_add_le_max a b)
      (Module.finrank_self ℚ_[2]) e₁

end Q484.Curve


