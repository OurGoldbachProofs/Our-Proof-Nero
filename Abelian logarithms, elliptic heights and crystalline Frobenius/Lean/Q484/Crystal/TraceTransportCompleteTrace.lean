import Q484.Crystal.TraceTransportShortReduction
import Q484.Crystal.TraceTransportShortTrace
import Q484.Crystal.TraceTransportShortMatrix

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra ℚ S]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 4500000

theorem trace_transport_complete_trace (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R)
    (f : R →+* S) (hf : Function.Injective f) :
    (traceCompleteConnection A hu d).trace = 0 := by
  obtain ⟨P⟩ := trace_transport_small_variation A (splitGraph d) (fun _ => rfl)
  have he : (DualNumber.eps : DualNumber R)^2 = 0 := by rw [sq,DualNumber.eps_mul_eps]
  obtain ⟨Q,hQ⟩ := TraceSmallAction.extend (traceDualMap f) he P
  refine trace_transport_short_trace A hu d P f hf ?_
  rw [hQ]
  refine trace_transport_short_matrix_trace Q (by rw [← map_pow,he,map_zero])
    ?_
  apply trace_transport_short_reduction (splitGraph d) (fun _ => rfl) A (traceDualMap f)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end Q484.Crystal

