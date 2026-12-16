import Q484.Crystal.TraceTransportSmallBase
import Q484.Crystal.TraceTransportSmallVariation
import Q484.Crystal.TraceTransportScalarSquares

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
  {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic] {ε : R}

set_option maxHeartbeats 6500000 in
theorem TraceSmallAction.extend (f : R →+* S) (he : ε ^ 2 = 0)
    (P : TraceSmallAction ε A W) :
    ∃ Q : TraceSmallAction (f ε) (A.map f) (W.map f), P.matrix.map f = Q.matrix := by
  letI : Algebra R S := f.toAlgebra
  have hs : f ε ^ 2 = 0 := by rw [← map_pow,he,map_zero]
  have incl : (Ideal.span {ε}).map (algebraMap R S) ≤ Ideal.span {f ε} := by
    apply le_of_eq
    rw [Ideal.map_span,Set.image_singleton]
    <;> rfl
  obtain ⟨gU,gV,_,gu,gv,_,_⟩ := trace_transport_small_family (A.map f) (W.map f) (f ε) hs
  obtain ⟨_,_,_,_,_,_,kU,kV,_⟩ :=
    trace_transport_scalar_squares (Ideal.span {ε}) (Ideal.span {f ε}) A W incl 1
      P.cover.left.f P.affine P.cover.right.f P.infinity gU gu gV gv
  obtain ⟨Q⟩ := trace_transport_small_action (A.map f) (W.map f) (f ε) hs
    (kU P.start) (kV P.stop)
  exact ⟨Q,TraceSmallAction.matrix_small_map f rfl P Q rfl rfl⟩

end Q484.Crystal
