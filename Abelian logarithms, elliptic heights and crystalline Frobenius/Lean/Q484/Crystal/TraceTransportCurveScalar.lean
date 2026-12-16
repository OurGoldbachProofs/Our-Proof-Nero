import Q484.Crystal.TraceTransportScalarSpec
import Q484.Crystal.TraceTransportRealizedMaps
import Q484.Crystal.TraceTransportScalarSquares
import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportPadicPD

namespace Q484.Crystal
universe u
set_option maxHeartbeats 8000000
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
  {A W : WeierstrassCurve.Affine R} [W.IsElliptic] {q N N' : ℕ}

theorem TraceFrobAction.scalar
    (gg : g.IsDPMorphism d (algebraMap R S))
    (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction d N' (A.map (algebraMap R S)) (W.map (algebraMap R S)) q) :
    ∃ (f : TraceCurveScalar A S) (h : TraceCurveScalar W S),
      ∀ w, Q.cover.homologyMap Q.start Q.stop (h.map w) =
        f.map (P.cover.homologyMap P.start P.stop w) := by
  letI := trace_transport_overlap_localization W
  obtain ⟨fU,fV,fT,hU,hV,hT,kU,kV,fx,fy,ft,fz,hx,hy,ht,hz,fu,fv,hu,hv,ku,kv⟩ :=
    trace_transport_scalar_squares_coords D₀ D₁ A W gg.1 q
      P.cover.left.f P.affine P.cover.right.f P.infinity
      Q.cover.left.f Q.affine Q.cover.right.f Q.infinity
  refine ⟨⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩,⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩,?_⟩
  exact trace_transport_realized_maps P.cover Q.cover P.start P.stop Q.start Q.stop
    gg P.real Q.real W (traceFrobY W) (traceFrobZ W)
    fU fV fT hU hV hT kU kV fu fv hu hv ku kv

end Q484.Crystal



