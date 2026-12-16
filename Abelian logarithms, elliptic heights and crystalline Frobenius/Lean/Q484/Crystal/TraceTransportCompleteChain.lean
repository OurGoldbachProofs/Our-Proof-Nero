import Q484.Crystal.TraceTransportSmallEnlarge
import Q484.Crystal.TraceTransportSmallComplete
import Q484.Crystal.TraceTransportSmallVariation
import Q484.Crystal.TraceTransportGraphChain

namespace Q484.Crystal
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 5500000

theorem trace_transport_complete_chain (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (f : R →+* R) (d : Derivation ℤ_[p] R R)
    (a : R) (h : ∀ x, d (f x) = a*f (d x)) :
    traceCompleteConnection (A.map f) hu d = a • (traceCompleteConnection A hu d).map f := by
  obtain ⟨P⟩ := trace_transport_small_variation A (splitGraph d) (fun _ => rfl)
  obtain ⟨Q⟩ := trace_transport_small_variation (A.map f) (splitGraph d) (fun _ => rfl)
  let g := traceGraphChain f a
  have mem : g DualNumber.eps ∈ Ideal.span {(DualNumber.eps : DualNumber R)} := by
    rw [show g = traceGraphChain f a from rfl,trace_graph_chain_eps,mul_comm]
    exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
  have e₀ : g.comp (algebraMap R (DualNumber R)) = (algebraMap R (DualNumber R)).comp f :=
    RingHom.ext (trace_graph_chain_inl f a)
  have e := TraceSmallAction.matrix_enlarge_map g mem P Q
    (congrArg (fun b : R →+* DualNumber R => A.map b) e₀)
    (congrArg (fun b : R →+* DualNumber R => A.map b) (trace_graph_chain_comp f d a h))
  rw [trace_transport_small_complete A hu d P,trace_transport_small_complete (A.map f) hu d Q] at e
  apply Matrix.ext
  intro i j
  have z := (congrArg (fun M => M i j) e).symm.trans
    (trace_graph_chain_matrix f a (traceCompleteConnection A hu d) i j)
  exact congrArg TrivSqZeroExt.snd z

end Q484.Crystal
