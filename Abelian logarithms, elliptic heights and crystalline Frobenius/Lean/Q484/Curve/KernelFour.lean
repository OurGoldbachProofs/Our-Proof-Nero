import Q484.Curve.GeometricSigma
import Q484.Curve.KernelTensor
import Q484.Curve.GlobalEmbeddings
import Q484.Curve.AlgebraicPermutation
import Q484.Curve.ArithmeticTrace

namespace Q484.Curve
open Module Q484.Rank
noncomputable section

variable [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)]

abbrev quinticTraceGroup : AddSubgroup (geometricTrace
    (descentCurve (AlgebraicClosure ℚ)).Point) :=
  (kernelEmbedding globalPointTrace algebraicFiveMap
    (globalPointTrace_sum algebraicFive)).range

theorem kernelFour {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (hr : pointKernelRank (X := (descentCurve DescentField).Point)
      (Y := (descentCurve ℚ).Point) globalPointTrace = 2)
    (L : (descentCurve (AlgebraicClosure ℚ)).Point →+ V) (a : K)
    (scalar : ∀ x, L (ellipticCM algebraicI algebraicI_sq x) = a • L x)
    (cover : ∀ x ∈ logPreimage quinticTraceGroup (traceLog L) K,
      ∃ n : ℕ, 0 < n ∧ ∃ y ∈ quinticTraceGroup, ∃ z ∈ quinticTraceGroup,
        n • x = y + traceAction (ellipticCM algebraicI algebraicI_sq) 1 z) :
    finrank ℚ (Submodule.span ℚ (rationalTensor _ ''
      logPreimage quinticTraceGroup (traceLog L) K)) = 4 := by
  exact geometric_trace_sigma quinticTraceGroup algebraicI algebraicI_sq
    algebraicConj algebraicConj_I algebraicPerm
    (kernelEmbedding_fixed globalPointTrace algebraicFiveMap (globalPointTrace_sum algebraicFive)
      algebraicConj algebraicPerm algebraicFiveConj) L a scalar
    (kernelTensorRank quinticTraceGroup (kernelEmbedding_rank globalPointTrace
      algebraicFiveMap (globalPointTrace_sum algebraicFive) hr)) cover

end
end Q484.Curve
