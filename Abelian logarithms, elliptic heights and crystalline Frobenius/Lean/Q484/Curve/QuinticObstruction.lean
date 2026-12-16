import Q484.Curve.ArithmeticTrace
import Q484.Curve.GlobalEmbeddings
import Q484.Curve.AlgebraicPermutation
import Q484.Curve.KernelEmbedding
import Q484.Curve.TraceDifference

namespace Q484.Curve
open Module
noncomputable section

variable [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)]
local notation "QuinticPoints" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "RatPoints" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))

theorem quintic_trace_obstruction [Module.Finite ℤ QuinticPoints] [Module.Finite ℤ RatPoints]
    (tr : QuinticPoints →+ RatPoints)
    (deg : ∀ P, tr (descentPointMap (algebraMap ℚ DescentField) P) = 5 • P)
    (hs : ∀ P, descentPointMap (algebraMap ℚ (AlgebraicClosure ℚ)) (tr P) =
      ∑ j, descentPointMap (algebraicFiveMap j) P)
    (hr : pointKernelRank (X := QuinticPoints) (Y := RatPoints) tr = 2) :
    finrank ℤ QuinticPoints = finrank ℤ RatPoints + 2 ∧
    finrank ℤ (kernelEmbedding tr algebraicFiveMap hs).range = 2 ∧
    ∀ {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (L : GeoPoints →+ V) (a : k),
      (∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x) →
      divisionSet (kernelEmbedding tr algebraicFiveMap hs).range ⊂
        logPreimage (kernelEmbedding tr algebraicFiveMap hs).range (traceLog L) k := by
  refine ⟨trace_rank_difference (X := QuinticPoints) (Y := RatPoints) tr (descentPointMap (algebraMap ℚ DescentField)) deg hr, kernelEmbedding_rank tr algebraicFiveMap hs hr, ?_⟩
  intro k V _ _ _ _ L a scalar
  exact kernelEmbedding_strict tr algebraicFiveMap hs hr algebraicI algebraicI_sq
    algebraicConj algebraicConj_I algebraicPerm algebraicFiveConj L a scalar

theorem global_trace_obstruction [Module.Finite ℤ QuinticPoints] [Module.Finite ℤ RatPoints]
    (hr : pointKernelRank (X := QuinticPoints) (Y := RatPoints) globalPointTrace = 2) :
    finrank ℤ QuinticPoints = finrank ℤ RatPoints + 2 ∧
    ∃ Γ : AddSubgroup (geometricTrace GeoPoints), finrank ℤ Γ = 2 ∧
      ∀ {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
        (L : GeoPoints →+ V) (a : k),
        (∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x) →
        divisionSet Γ ⊂ logPreimage Γ (traceLog L) k := by
  have H := quintic_trace_obstruction globalPointTrace globalPointTrace_degree
    (globalPointTrace_sum algebraicFive) hr
  exact ⟨H.1, _, H.2⟩

end
end Q484.Curve



