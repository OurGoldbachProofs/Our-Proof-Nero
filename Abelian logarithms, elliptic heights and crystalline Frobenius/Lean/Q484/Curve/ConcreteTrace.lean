import Q484.Curve.GlobalTrace
import Q484.Curve.LocalApprox
import Q484.Curve.LocalDegree
import Q484.Curve.LocalGalois
import Q484.Curve.CompletionAlgebra
import Q484.Curve.LocalHensel

namespace Q484.Curve
noncomputable section
open scoped Classical

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

/-- Specialize the rank calculation to the unique completion at two.
The remaining group inputs are finite generation, compact topological
group structures and the two open additive lattices. -/
theorem concrete_trace_rank
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V) :
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 := by
  have hd : Module.finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  letI : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  letI : IsGalois ℚ_[2] DescentCompletion :=
    descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
  exact arithmetic_global_trace_rank (algebraMap DescentField DescentCompletion) hd
    (Ideal.Quotient.mk _) localFromFour descentResidueFintypeCard
    Ideal.Quotient.mk_surjective
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
    localReductionZero (by norm_num)
    (algebraMap DescentIntegers DescentLocalIntegers integralTheta)
    (by simpa using congrArg (algebraMap DescentIntegers DescentLocalIntegers) integralThetaRelation)
    rfl U hU u V hV v

end
end Q484.Curve
