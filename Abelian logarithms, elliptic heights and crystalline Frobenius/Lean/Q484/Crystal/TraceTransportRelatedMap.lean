import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportCompleteMap

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    [IsAdicComplete (Ideal.span {(p:R)}) R] [IsAdicComplete (Ideal.span {(p:S)}) S]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 4500000

theorem TraceFrobRelated.matrix_map (h : TraceFrobRelated p r A W)
    (hu : ¬ IsUnit (p:R)) (f : R →+* S) (hv : ¬ IsUnit (p:S)) :
    (h.matrix hu).map f = (h.map f).matrix hv :=
  trace_complete_frob_map A W hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 f hv

theorem TraceFrobRelated.specialize (h : TraceFrobRelated p r A W)
    (hu : ¬ IsUnit (p:R)) (f : R →+* S) (hv : ¬ IsUnit (p:S))
    (B : WeierstrassCurve.Affine S) [B.IsElliptic] (eq : W.map f = B) :
    ∃ k : TraceFrobRelated p r (A.map f) B, (h.matrix hu).map f = k.matrix hv := by
  subst B
  exact ⟨h.map f,h.matrix_map hu f hv⟩

theorem TraceFrobRelated.near (A B : WeierstrassCurve.Affine S) {n : ℕ} (hn : 0 < n)
    (e : B.map (Ideal.Quotient.mk (Ideal.span {(p:S)}^n)) =
      A.map (Ideal.Quotient.mk (Ideal.span {(p:S)}^n))) :
    TraceFrobRelated p 0 A B := by
  have aux {x y : S} (he : Ideal.Quotient.mk (Ideal.span {(p:S)}^n) x =
      Ideal.Quotient.mk (Ideal.span {(p:S)}^n) y) : x-y^(p^0) ∈ Ideal.span {(p:S)} := by
    rw [pow_zero,pow_one]
    exact Ideal.pow_le_self hn.ne' (Ideal.Quotient.eq.mp he)
  rw [WeierstrassCurve.ext_iff] at e
  exact ⟨aux e.1,aux e.2.1,aux e.2.2.1,aux e.2.2.2.1,aux e.2.2.2.2⟩

end Q484.Crystal
