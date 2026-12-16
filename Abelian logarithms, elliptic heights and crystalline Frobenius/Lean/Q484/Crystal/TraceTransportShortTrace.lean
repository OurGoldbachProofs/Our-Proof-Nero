import Q484.Crystal.TraceTransportSmallComplete

namespace Q484.Crystal
variable {R S : Type*} [CommRing R] [CommRing S]

theorem trace_transport_short_trace_dual (B : Matrix (Fin 2) (Fin 2) R)
    (f : R →+* S) (hf : Function.Injective f)
    (h : ((traceTransportDual 1 B).map (traceDualMap f)).trace = 2) :
    B.trace = 0 := by
  rw [Matrix.trace_fin_two, show (2 : DualNumber S) = 1 + 1 by norm_num] at h
  have e := congrArg TrivSqZeroExt.snd h
  change f (B 0 0) + f (B 1 1) = 0 + 0 at e
  apply hf
  rw [Matrix.trace_fin_two, map_add, e, zero_add, map_zero]

variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]

set_option maxHeartbeats 3000000 in
theorem trace_transport_short_trace (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R)
    (P : TraceSmallAction DualNumber.eps
      (A.map (algebraMap R (DualNumber R))) (A.map (splitGraph d)))
    (f : R →+* S) (hf : Function.Injective f)
    (h : (P.matrix.map (traceDualMap f)).trace = 2) :
    (traceCompleteConnection A hu d).trace = 0 := by
  rw [trace_transport_small_complete A hu d P] at h
  exact trace_transport_short_trace_dual _ f hf h

end Q484.Crystal
