import Q484.Curve.KernelFour
import Q484.Curve.EllipticParameter
import Q484.Curve.QuinticConclusion


namespace Q484.Curve
open Module
noncomputable section

local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

theorem quintic_normalized_counterexample
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V) :
    finrank ℤ G = finrank ℤ B + 2 ∧
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 ∧
    finrank ℤ quinticTraceGroup = 2 ∧
      ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
        [NormedAlgebra ℚ_[p] k] (ι : AlgebraicClosure ℚ →+* k)
        (logE : GeoPoints →+ k),
        (∀ x, Q484.Geometry.ParameterLimit (K := k) p (ι ∘ ellipticParameter) x (logE x)) →
        divisionSet quinticTraceGroup ⊂ logPreimage quinticTraceGroup (traceLog logE) k := by
  have hr := concrete_trace_rank U hU u V hV v
  obtain ⟨hd,hΓ,ho⟩ := quintic_trace_obstruction globalPointTrace globalPointTrace_degree
    (globalPointTrace_sum algebraicFive) hr
  refine ⟨hd,hr,hΓ,?_⟩
  intro p _ k _ _ _ ι logE hn
  exact ho logE (ι algebraicI) (elliptic_log_cm p ι algebraicI algebraicI_sq logE hn)

end
end Q484.Curve

