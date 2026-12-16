import Q484.Crystal.TraceTransportSmallScalar
import Q484.Crystal.TraceTransportSmallU
import Q484.Crystal.TraceTransportVariationMap

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
  {D₁ : Ideal S} {d : DividedPowers D₁} {A W : WeierstrassCurve.Affine R}
  [A.IsElliptic] [W.IsElliptic] {ε : R} {N : ℕ}
set_option maxHeartbeats 6500000

theorem TraceSmallAction.matrix_scalar [Algebra R S]
    (mem : algebraMap R S ε ∈ D₁)
    (high : ∀ n : ℕ, 2 ≤ n → d.dpow n (algebraMap R S ε) = 0)
    (P : TraceSmallAction ε A W)
    (Q : TraceFrobAction d N (A.map (algebraMap R S)) (W.map (algebraMap R S)) 1) :
    P.matrix.map (algebraMap R S) = Q.matrix := by
  obtain ⟨f,h,e⟩ := TraceSmallAction.scalar mem high P Q
  rw [Subsingleton.elim h (traceCurveExtension W S),Subsingleton.elim f (traceCurveExtension A S)] at e
  refine traceTransportRowMatrix_map _ P.coords Q.coords ?_
  intro x
  apply (traceTransportBasis (A.map (algebraMap R S))).equiv.injective
  rw [← trace_transport_basis_scalar A S (P.coords x)]
  unfold TraceSmallAction.coords TraceFrobAction.coords
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← trace_transport_basis_scalar W S x]
  exact e _

theorem TraceSmallAction.matrix_map_eq {A' W' : WeierstrassCurve.Affine S}
    [A'.IsElliptic] [W'.IsElliptic] (f : R →+* S) (mem : f ε ∈ D₁)
    (high : ∀ n : ℕ, 2 ≤ n → d.dpow n (f ε) = 0)
    (P : TraceSmallAction ε A W) (Q : TraceFrobAction d N A' W' 1)
    (eA : A.map f = A') (eW : W.map f = W') : P.matrix.map f = Q.matrix := by
  subst A' W'
  letI : Algebra R S := f.toAlgebra
  exact TraceSmallAction.matrix_scalar (R := R) (S := S) mem high P Q

theorem TraceSmallAction.variation_map
    {B : WeierstrassCurve.Affine S} [B.IsElliptic]
    {f : R →+* S} {v : R →+* DualNumber R} {w : S →+* DualNumber S}
    (comm : (traceDualMap f).comp v = w.comp f) (e : A.map f = B)
    (P : TraceSmallAction DualNumber.eps (A.map (algebraMap R (DualNumber R))) (A.map v))
    (Q : TraceFrobAction (splitPD d S) N (B.map (algebraMap S (DualNumber S))) (B.map w) 1) :
    P.matrix.map (traceDualMap f) = Q.matrix := by
  subst B
  have base : (traceDualMap f).comp (algebraMap R (DualNumber R)) =
      (algebraMap S (DualNumber S)).comp f := RingHom.ext (trace_dual_map_inl f)
  refine TraceSmallAction.matrix_map_eq (traceDualMap f) ?_ ?_ P Q
    (congrArg (fun a : R →+* DualNumber S => A.map a) base)
    (congrArg (fun a : R →+* DualNumber S => A.map a) comm)
  · rw [trace_dual_map_eps]
    change (DualNumber.eps : DualNumber S).fst ∈ D₁
    rw [DualNumber.fst_eps]
    exact D₁.zero_mem
  · rw [trace_dual_map_eps]
    exact trace_transport_eps_high d

end Q484.Crystal
