import Q484.Crystal.TraceTransportShortRead
import Q484.Crystal.TraceTransportShortNil
import Q484.Crystal.TraceTransportShortSetup
import Q484.Crystal.TraceTransportShortChart
import Q484.Crystal.TraceTransportShortOmega

namespace Q484.Crystal
variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε : S}
    {E W : WeierstrassCurve.Affine S} [E.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 6500000

theorem trace_transport_short_matrix (P : TraceSmallAction ε E W)
    (he : ε^2 = 0)
    (hEW : E.map (Ideal.Quotient.mk (Ideal.span {ε})) = W.map (Ideal.Quotient.mk (Ideal.span {ε}))) :
    ∃ c c' A B A' B' α β h : S,
      12*c = E.b₂ ∧ 12*c' = W.b₂ ∧ A = 12*c^2-2*E.b₄ ∧ B = 4*c^3-A*c-E.b₆ ∧
      A' = 12*c'^2-2*W.b₄ ∧ B' = 4*c'^3-A'*c'-W.b₆ ∧
      α ∈ Ideal.span {ε} ∧ β ∈ Ideal.span {ε} ∧ 12*h = A*β ∧
      A'-A = -4*α*A-6*β*B ∧ B'-B = -6*α*B-4*A*h ∧
      P.matrix = !![1+α-β*c, β; c'-c+2*α*c-β*c^2-h, 1-α+β*c] := by
  obtain ⟨c,c',A,B,A',B',α,β,t,k,h,hc,hc',ha,hb,ha',hb',hα,hβ,ht,hr,hA,hB,hk,hh,hh',hd⟩ :=
    trace_transport_short_setup ε E W hEW
  refine ⟨c,c',A,B,A',B',α,β,h,hc,hc',ha,hb,ha',hb',hα,hβ,?_,hA,?_,?_⟩
  · rw [← hr,← hh]; ring
  · rw [hB,← hh]; ring
  obtain ⟨i,hi⟩ := trace_transport_short_chart ε he E W hEW c c' A B A' B' α β t
    hc hc' ha hb ha' hb' hα hβ ht hr hA hB
  let f := P.cover.left.f i
  let ι := algebraMap S E.CoordinateRing
  obtain ⟨hx,hy⟩ := hi f (P.affine i).1 (P.affine i).2
  have prod {x y : S} (hu : x ∈ Ideal.span {ε}) (hv : y ∈ Ideal.span {ε}) : x*y=0 := by
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [mul_mul_mul_comm,← sq,he,zero_mul]
  refine trace_transport_short_read P i c c' α β t k h A hk hh hh'
    (2*traceFrobY E+ι E.a₁*traceFrobX E+ι E.a₃)
    (trace_transport_short_nil ι ε he c c' α β t hα hβ ht hd _) ?_ ?_ ?_
  · rw [map_add,f.commutes] at hx
    exact eq_sub_of_add_eq hx
  · exact trace_transport_short_omega E W f c c' α β t
      (by rw [sq]; exact prod hα hα) (prod hα hβ) (by rw [sq]; exact prod hβ hβ) hx hy
  · rw [ha]
    exact (trace_transport_short_basis E c hc).2.2

theorem trace_transport_short_matrix_trace (P : TraceSmallAction ε E W)
    (he : ε^2 = 0)
    (hEW : E.map (Ideal.Quotient.mk (Ideal.span {ε})) = W.map (Ideal.Quotient.mk (Ideal.span {ε}))) :
    P.matrix.trace = 2 := by
  obtain ⟨c,c',A,B,A',B',α,β,h,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := trace_transport_short_matrix P he hEW
  rw [hm,Matrix.trace_fin_two]
  change 1+α-β*c+(1-α+β*c)=2
  ring

end Q484.Crystal
