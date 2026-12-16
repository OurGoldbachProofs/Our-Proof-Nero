import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportRealizedId

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀} {N : ℕ}

set_option maxHeartbeats 5000000 in
theorem TraceFrobAction.id {A : WeierstrassCurve.Affine R} [A.IsElliptic]
    (P : TraceFrobAction g N A A 1) :
    P.cover.homologyMap P.start P.stop = LinearMap.id := by
  letI := traceTransportOverlapAlgebra A
  letI := trace_transport_overlap_tower A
  letI := trace_transport_overlap_localization A
  let i : TraceFrobU D₀ A A 1 := ⟨(traceFrobX A,traceFrobY A),
    trace_transport_frob_basis_affine A,by simp,by simp⟩
  let j : TraceFrobV D₀ A A 1 := ⟨(traceFrobT A,traceFrobZ A),
    trace_transport_frob_basis_infinity A,by simp,by simp⟩
  have left : P.cover.left.f i = AlgHom.id R A.CoordinateRing :=
    trace_transport_u_ext A _ _ (P.affine i).1 (P.affine i).2
  have right : P.cover.right.f j = AlgHom.id R (pdInfinityRing A) :=
    trace_infinity_ext A _ _ (P.infinity j).1 (P.infinity j).2
  rw [P.cover.homology_independent i j P.start P.stop]
  exact trace_transport_realized_id P.cover i j P.real left right A (traceFrobY A) (traceFrobZ A)

end Q484.Crystal


