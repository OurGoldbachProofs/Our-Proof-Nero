import Q484.Curve.ConcreteTrace
import Q484.Curve.QuinticObstruction

namespace Q484.Curve
open Module
noncomputable section

local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

theorem quintic_rank_and_strict
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V) :
    finrank ℤ G = finrank ℤ B + 2 ∧
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 ∧
    ∃ Γ : AddSubgroup (geometricTrace GeoPoints), finrank ℤ Γ = 2 ∧
      ∀ {k W : Type} [Field k] [CharZero k] [AddCommGroup W] [Module k W]
        (logE : GeoPoints →+ W) (a : k),
        (∀ x, logE (ellipticCM algebraicI algebraicI_sq x) = a • logE x) →
        divisionSet Γ ⊂ logPreimage Γ (traceLog logE) k := by
  have hr := concrete_trace_rank U hU u V hV v
  have ho := global_trace_obstruction hr
  exact ⟨ho.1, hr, ho.2⟩

end
end Q484.Curve
