import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportDualEval

namespace Q484.Crystal
open WeierstrassCurve TrivSqZeroExt
variable {R S : Type*} [CommRing R] [CommRing S]

theorem trace_transport_eps_map (f : R →+* S) (I : Ideal S) :
    (Ideal.span {(DualNumber.eps : DualNumber R)}).map (traceDualMap f) ≤ splitIdeal I S := by
  rw [Ideal.map_span,Set.image_singleton,trace_dual_map_eps]
  apply Ideal.span_le.mpr
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  exact I.zero_mem

theorem trace_transport_eps_high {I : Ideal S} (g : DividedPowers I) :
    ∀ n : ℕ, 2 ≤ n → (splitPD g S).dpow n DualNumber.eps = 0 :=
  splitPD_high g (1 : S)

variable (W : WeierstrassCurve.Affine R) (v : R →+* DualNumber R)
    (hv : ∀ x, (v x).fst = x)
local notation "W₀" => W.map (algebraMap R (DualNumber R))
local notation "U₀" => WeierstrassCurve.Affine.CoordinateRing W₀

include hv in
theorem trace_transport_small_base (B : Type*) [CommRing B] [Algebra (DualNumber R) B] :
    let I := Ideal.span {algebraMap (DualNumber R) B DualNumber.eps}
    (∀ z ∈ I, IsNilpotent z) ∧
    ((W.map v).map (algebraMap (DualNumber R) B)).map (Ideal.Quotient.mk I) =
      ((W₀).map (algebraMap (DualNumber R) B)).map (Ideal.Quotient.mk I) := by
  intro I
  constructor
  · intro z hz
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨2,by rw [mul_pow,sq (algebraMap (DualNumber R) B DualNumber.eps),
      ← map_mul,DualNumber.eps_mul_eps,map_zero,zero_mul]⟩
  · have hc (a : R) : Ideal.Quotient.mk I (algebraMap (DualNumber R) B (v a)) =
        Ideal.Quotient.mk I (algebraMap (DualNumber R) B (algebraMap R (DualNumber R) a)) := by
      have he : v a - algebraMap R (DualNumber R) a =
          DualNumber.eps * inl (v a).snd := by
        change v a - inl a = _
        apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul,hv]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub,he,map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
    rw [WeierstrassCurve.ext_iff]
    simp only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,hc,and_self]

variable [W.IsElliptic]
include hv in
theorem trace_transport_small_u :
    let I := Ideal.span {algebraMap (DualNumber R) U₀ DualNumber.eps}
    ∃ x y : U₀, ((W.map v).map (algebraMap (DualNumber R) U₀)).Equation x y ∧
      x-traceFrobX W₀ ∈ I ∧ y-traceFrobY W₀ ∈ I := by
  intro I
  obtain ⟨nil,hw⟩ := trace_transport_small_base W v hv U₀
  obtain ⟨x,y,hx,hy,he⟩ := trace_transport_newton_pow I nil
    ((W₀).map (algebraMap (DualNumber R) U₀)) ((W.map v).map (algebraMap (DualNumber R) U₀))
    1 (Ideal.Quotient.mk I) (fun a => by rw [pow_one]) hw _ _
    (trace_transport_frob_basis_affine W₀)
  rw [pow_one] at hx hy
  exact ⟨x,y,he,Ideal.Quotient.eq.mp hx,Ideal.Quotient.eq.mp hy⟩

include hv in
theorem trace_transport_small_u_points :
    Nonempty (TraceFrobU (Ideal.span {DualNumber.eps}) W₀ (W.map v) 1) := by
  obtain ⟨x,y,he,hx,hy⟩ := trace_transport_small_u W v hv
  refine ⟨⟨(x,y),he,Ideal.Quotient.eq.mpr ?_,Ideal.Quotient.eq.mpr ?_⟩⟩
  · rw [pow_one,Ideal.map_span,Set.image_singleton]
    exact hx
  · rw [pow_one,Ideal.map_span,Set.image_singleton]
    exact hy

end Q484.Crystal
