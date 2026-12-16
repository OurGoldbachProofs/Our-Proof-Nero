import Q484.Crystal.TraceTransportSmallAction
import Q484.Crystal.TraceTransportSmallDiff
import Q484.Crystal.TraceTransportSmallIntegral
import Q484.Crystal.TraceTransportSmallMaps

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {D₁ : Ideal S} {d : DividedPowers D₁} {A W : WeierstrassCurve.Affine R}
  [W.IsElliptic] {ε : R} {N : ℕ}
set_option maxHeartbeats 8500000

theorem TraceSmallAction.scalar
    (mem : algebraMap R S ε ∈ D₁)
    (high : ∀ n : ℕ, 2 ≤ n → d.dpow n (algebraMap R S ε) = 0)
    (P : TraceSmallAction ε A W)
    (Q : TraceFrobAction d N (A.map (algebraMap R S)) (W.map (algebraMap R S)) 1) :
    ∃ (f : TraceCurveScalar A S) (h : TraceCurveScalar W S),
      ∀ w, Q.cover.homologyMap Q.start Q.stop (h.map w) =
        f.map (P.cover.homologyMap P.start P.stop w) := by
  letI := trace_transport_overlap_localization W
  have incl : (Ideal.span {ε}).map (algebraMap R S) ≤ D₁ := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
    exact mem
  obtain ⟨fU,fV,fT,hU,hV,hT,kU,kV,fx,fy,ft,fz,hx,hy,ht,hz,fu,fv,hu,hv,ku,kv⟩ :=
    trace_transport_scalar_squares_coords (Ideal.span {ε}) D₁ A W incl 1
      P.cover.left.f P.affine P.cover.right.f P.infinity
      Q.cover.left.f Q.affine Q.cover.right.f Q.infinity
  refine ⟨⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩,⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩,?_⟩
  refine trace_transport_small_maps P.cover Q.cover P.start P.stop Q.start Q.stop
    (traceFrobY W) (traceFrobZ W) fU fV fT hU hV hT kU kV fu fv hu hv ku kv
    P.real.1 P.real.2.1 Q.real.1 Q.real.2.1 (P.real.2.2.1 _ _) ?_
  intro bl br
  obtain ⟨K,h,pos,hs,_,pf,⟨D⟩⟩ := Q.real.2.2
  refine D.integral_small_base (W.map (algebraMap R S)) _ _ d pf _ mem high ?_
  let A' := A.map (algebraMap R S)
  let T' := pdAffineIntersection A'
  have agree (z : pdAffineIntersection W) :
      Q.cover.both.f (Q.cover.r (kV P.stop)) (hT z) -
        Q.cover.both.f (Q.cover.l (kU P.start)) (hT z) ∈
        Ideal.span {algebraMap S T' (algebraMap R S ε)} := by
    rw [bl,br,← map_sub,Ideal.mem_span_singleton]
    obtain ⟨t,ht'⟩ := Ideal.mem_span_singleton.mp
      (P.real.2.2.2 (P.cover.l P.start) (P.cover.r P.stop) z)
    refine ⟨fT t,?_⟩
    rw [ht',map_mul,fT.commutes,IsScalarTower.algebraMap_apply R S T']
  apply trace_transport_small_detect (W.map (algebraMap R S))
  · have e := agree (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W))
    rw [hu,hx] at e
    exact e
  · have e := agree (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W))
    rw [hu,hy] at e
    exact e

end Q484.Crystal
