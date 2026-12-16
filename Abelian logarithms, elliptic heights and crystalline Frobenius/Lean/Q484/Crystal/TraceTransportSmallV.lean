import Q484.Crystal.TraceTransportSmallU
import Q484.Crystal.TraceTransportFrobComposePoints

namespace Q484.Crystal
open WeierstrassCurve TrivSqZeroExt
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 2000000

theorem trace_transport_small_v_points (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (v : R →+* DualNumber R) (hv : ∀ x, (v x).fst = x) :
    Nonempty (TraceFrobV (Ideal.span {DualNumber.eps})
      (W.map (algebraMap R (DualNumber R))) (W.map v) 1) := by
  let W₀ := W.map (algebraMap R (DualNumber R))
  let V := pdInfinityRing W₀
  let I : Ideal V := Ideal.span {algebraMap (DualNumber R) V DualNumber.eps}
  obtain ⟨nil,hw⟩ := trace_transport_small_base W v hv V
  obtain ⟨t,z,ht,hz,he⟩ := trace_transport_newton_inf_pow_full I nil
    (W₀.map (algebraMap (DualNumber R) V)) ((W.map v).map (algebraMap (DualNumber R) V))
    1 (Ideal.Quotient.mk I) (fun a => by rw [pow_one]) hw
    (traceFrobT W₀) (traceFrobZ W₀) (trace_transport_frob_basis_infinity W₀)
  refine ⟨⟨(t,z),he,?_,?_⟩⟩
  · rw [Ideal.map_span,Set.image_singleton]
    exact ht
  · rw [Ideal.map_span,Set.image_singleton]
    exact hz

private theorem trace_small_v_mem {A : Type*} [CommRing A] [Algebra (DualNumber R) A]
    (x y : A) (h : x - y^1 ∈ (Ideal.span {(DualNumber.eps : DualNumber R)}).map
      (algebraMap (DualNumber R) A)) :
    x - y ∈ Ideal.span {algebraMap (DualNumber R) A DualNumber.eps} := by
  rw [pow_one,Ideal.map_span,Set.image_singleton] at h
  exact h

private theorem trace_small_v_eq {A : Type*} [CommRing A] [Algebra R A]
    (W : WeierstrassCurve.Affine R) (x y : A)
    (h : pdInfinityEq (W.map (algebraMap R A)) x y = 0) : pdInfinityEq W x y = 0 := by
  simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
    Algebra.algebraMap_self_apply] using h

theorem trace_transport_small_v (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (v : R →+* DualNumber R) (hv : ∀ x, (v x).fst = x) :
    let W₀ := W.map (algebraMap R (DualNumber R))
    let I := Ideal.span {algebraMap (DualNumber R) (pdInfinityRing W₀) DualNumber.eps}
    ∃ t z : pdInfinityRing W₀, pdInfinityEq (W.map v) t z = 0 ∧
      t - traceFrobT W₀ ∈ I ∧ z - traceFrobZ W₀ ∈ I := by
  intro W₀ I
  obtain ⟨i⟩ := trace_transport_small_v_points W v hv
  refine ⟨i.val.1,i.val.2,?_,?_,?_⟩
  · exact trace_small_v_eq (W.map v) _ _ i.property.1
  · exact trace_small_v_mem (R := R) _ (traceFrobT W₀) (Ideal.Quotient.eq.mp i.property.2.1)
  · exact trace_small_v_mem (R := R) _ (traceFrobZ W₀) (Ideal.Quotient.eq.mp i.property.2.2)

end Q484.Crystal
