import Q484.Curve.QuinticObstruction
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

open Module

def traceIndexFinite {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) : Prop :=
  f.range.index ≠ 0

set_option maxHeartbeats 600000 in
theorem index_trace_rank
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    finrank ℤ G = finrank ℤ B + 2 ∧ pointKernelRank (X := G) (Y := B) globalPointTrace = 2 := by
  have hd : finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  letI : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  letI : IsGalois ℚ_[2] DescentCompletion :=
    descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
  let ι := algebraMap DescentField DescentCompletion
  have root : (ι descentTheta)^5 = (ι descentTheta)^3 + 1 := by
    simpa using congrArg ι descentThetaRelation
  obtain ⟨σ,ho,dist,_⟩ := localTwoFiveRoots hd root
  have pow (n : ℕ) (a : DescentCompletion) : σ.toRingEquiv.toRingHom^[n] a = (σ ^ n) a := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      rfl
  have distinct : Function.Injective
      (fun j : Fin 5 => σ.toRingEquiv.toRingHom^[j.val] (ι descentTheta)) := by
    simpa only [pow] using dist
  obtain ⟨r,g,ig,fg⟩ := free_lattice G
  obtain ⟨s,b,ib,fb⟩ := free_lattice B
  have hr : pointKernelRank (X := G) (Y := B) globalPointTrace = 2 := by
    unfold pointKernelRank
    apply traceKernelRank («G» := G) («B» := B) globalPointTrace
      (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree g ig fg b ib fb
    exact concreteRankFromSupport ι σ.toRingEquiv.toRingHom distinct hd
      (Ideal.Quotient.mk _) localFromFour descentResidueFintypeCard
      Ideal.Quotient.mk_surjective
      (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
      localReductionZero (by norm_num) (algebraMap DescentIntegers DescentLocalIntegers integralTheta)
      (by simpa using congrArg (algebraMap DescentIntegers DescentLocalIntegers) integralThetaRelation)
      rfl globalPointTrace (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree
      (localPointTrace hd) (descentPointMap (algebraMap ℚ_[2] DescentCompletion))
      (localPointTrace_degree hd) (descentPointMap (algebraMap ℚ ℚ_[2]))
      (globalPointTrace_comm ι hd) (globalPointTrace_res ι) g ig fg b ib fb l il fl c ic fc
      (localPointTrace_inv hd σ) (localPointTrace_sum hd σ ho)
  exact ⟨trace_rank_difference (X := G) (Y := B) globalPointTrace
    (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree hr,hr⟩

end
end Q484.Curve

