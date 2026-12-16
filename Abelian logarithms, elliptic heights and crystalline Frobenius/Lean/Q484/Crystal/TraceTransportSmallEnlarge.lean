import Q484.Crystal.TraceTransportSmallAction
import Q484.Crystal.TraceTransportSmallDiff
import Q484.Crystal.TraceTransportSmallMaps

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
  {A W : WeierstrassCurve.Affine R}
  [W.IsElliptic] {ε : R}
set_option maxHeartbeats 8500000

section
variable [Algebra R S]

theorem TraceSmallAction.enlarge_scalar
    {ε' : S} (he : algebraMap R S ε ∈ Ideal.span {ε'})
    (P : TraceSmallAction ε A W)
    (Q : TraceSmallAction ε' (A.map (algebraMap R S)) (W.map (algebraMap R S))) :
    ∃ (f : TraceCurveScalar A S) (h : TraceCurveScalar W S),
      ∀ w, Q.cover.homologyMap Q.start Q.stop (h.map w) =
        f.map (P.cover.homologyMap P.start P.stop w) := by
  letI := trace_transport_overlap_localization W
  have incl : (Ideal.span {ε}).map (algebraMap R S) ≤ (Ideal.span {ε'}) := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
    exact he
  obtain ⟨fU,fV,fT,hU,hV,hT,kU,kV,fx,fy,ft,fz,hx,hy,ht,hz,fu,fv,hu,hv,ku,kv⟩ :=
    trace_transport_scalar_squares_coords (Ideal.span {ε}) (Ideal.span {ε'}) A W incl 1
      P.cover.left.f P.affine P.cover.right.f P.infinity
      Q.cover.left.f Q.affine Q.cover.right.f Q.infinity
  refine ⟨⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩,⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩,?_⟩
  refine trace_transport_small_maps P.cover Q.cover P.start P.stop Q.start Q.stop
    (traceFrobY W) (traceFrobZ W) fU fV fT hU hV hT kU kV fu fv hu hv ku kv
    P.real.1 P.real.2.1 Q.real.1 Q.real.2.1 (P.real.2.2.1 _ _) (fun _ _ => Q.real.2.2.1 _ _)

end

variable [A.IsElliptic]

theorem TraceSmallAction.matrix_enlarge_scalar [Algebra R S]
    {ε' : S} (he : algebraMap R S ε ∈ Ideal.span {ε'})
    (P : TraceSmallAction ε A W)
    (Q : TraceSmallAction ε' (A.map (algebraMap R S)) (W.map (algebraMap R S))) :
    P.matrix.map (algebraMap R S) = Q.matrix := by
  obtain ⟨f,h,e⟩ := TraceSmallAction.enlarge_scalar he P Q
  rw [Subsingleton.elim h (traceCurveExtension W S),Subsingleton.elim f (traceCurveExtension A S)] at e
  refine traceTransportRowMatrix_map _ P.coords Q.coords ?_
  intro x
  apply (traceTransportBasis (A.map (algebraMap R S))).equiv.injective
  rw [← trace_transport_basis_scalar A S (P.coords x)]
  unfold TraceSmallAction.coords
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← trace_transport_basis_scalar W S x]
  exact e _

theorem TraceSmallAction.matrix_enlarge_map {ε' : S} {A' W' : WeierstrassCurve.Affine S}
    [A'.IsElliptic] [W'.IsElliptic] (f : R →+* S) (h : f ε ∈ Ideal.span {ε'})
    (P : TraceSmallAction ε A W) (Q : TraceSmallAction ε' A' W')
    (eA : A.map f = A') (eW : W.map f = W') : P.matrix.map f = Q.matrix := by
  subst A' W'
  letI : Algebra R S := f.toAlgebra
  exact TraceSmallAction.matrix_enlarge_scalar (R := R) (S := S) h P Q

theorem TraceSmallAction.matrix_enlarge {ε' : R} (h : ε ∈ Ideal.span {ε'})
    (P : TraceSmallAction ε A W) (Q : TraceSmallAction ε' A W) : P.matrix = Q.matrix := by
  exact TraceSmallAction.matrix_enlarge_map (RingHom.id R) h P Q
    (WeierstrassCurve.map_id A) (WeierstrassCurve.map_id W)

end Q484.Crystal

