import Q484.Crystal.TraceTransportDualKernel
import Q484.Crystal.TraceTransportDualSplit
import Q484.Crystal.TraceTransportDualIdeal
import Q484.Crystal.TraceTransportDualEval
import Q484.Crystal.PDEnvelope

namespace Q484.Crystal
open TrivSqZeroExt DualNumber
universe u

set_option maxHeartbeats 1500000 in
theorem trace_transport_dual_extend {R : Type u} [CommRing R] (p : ℕ)
    (g : DividedPowers (Ideal.span {(p:R)}))
    (S : Type u) [CommRing S] [Algebra (DualNumber R) S] [Module.Free (DualNumber R) S] :
    ∃ k : DividedPowers ((splitIdeal (Ideal.span {(p:R)}) R).map (algebraMap (DualNumber R) S)),
      (splitPD g R).IsDPMorphism k (algebraMap (DualNumber R) S) := by
  let f := (algebraMap (DualNumber R) S).comp (algebraMap R (DualNumber R))

  have mapped : Ideal.span {(p:S)} = (Ideal.span {(p:R)}).map f := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  obtain ⟨h,pd⟩ := principalPD_exists g (p:R) rfl f mapped
  have he : (algebraMap (DualNumber R) S ε)^2 = 0 := by
    rw [sq,← map_mul,DualNumber.eps_mul_eps,map_zero]
  obtain ⟨k,hk⟩ := trace_transport_dual_quotient h _ he (trace_transport_dual_rep R S p)
    (traceTransportDualEval R S) (trace_dual_eval_apply R S) (trace_dual_eval_surjective R S) _
    (trace_transport_dual_ideal R S p)
  refine ⟨k,?_⟩
  have e := (trace_dual_eval_comp_inl R S) ▸
    (DividedPowers.IsDPMorphism.comp _ hk (trace_dual_map_pd pd))

  exact e

end Q484.Crystal



