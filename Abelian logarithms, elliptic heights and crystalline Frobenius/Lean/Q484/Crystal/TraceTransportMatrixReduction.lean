import Q484.Crystal.TraceTransportActions
import Q484.Crystal.TraceTransportPadicPD

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R]

theorem trace_transport_matrix_nontrivial {p : ℕ} (hu : ¬ IsUnit (p:R)) (n : ℕ) :
    Nontrivial (R ⧸ (Ideal.span {(p:R)})^(n+1)) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro h
  apply hu
  apply Ideal.span_singleton_eq_top.mp
  exact top_unique (h.ge.trans (Ideal.pow_le_self n.succ_ne_zero))

theorem trace_transport_matrix_nil (R : Type u) [CommRing R] (p n : ℕ) :
    (p : R ⧸ (Ideal.span {(p:R)})^(n+1))^(n+1) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))), ← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

set_option maxHeartbeats 4000000 in
theorem trace_transport_matrix_reduction (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] R]
    (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p:R)}) (h₂ : W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p:R)})
    (h₃ : W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p:R)}) (h₄ : W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p:R)})
    (h₆ : W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p:R)}) (n : ℕ) :
    Nonempty (TraceFrobAction (traceTransportPadicPD p (R ⧸ (Ideal.span {(p:R)})^(n+1)))
      (p^(n+1)) (A.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))))
      (W.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1)))) (p^r)) := by
  have nt := trace_transport_matrix_nontrivial hu n
  let f := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
  have red (a b : R) (h : a-b^(p^r) ∈ Ideal.span {(p:R)}) :
      f a - (f b)^(p^r) ∈ Ideal.span {(p : R ⧸ (Ideal.span {(p:R)})^(n+1))} := by
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp h
    exact Ideal.mem_span_singleton.mpr ⟨f d, by rw [← map_pow, ← map_sub, hd, map_mul, map_natCast]⟩
  exact trace_transport_action_exists (A.map f) (W.map f) hp.out
    (trace_transport_matrix_nil R p n) (traceTransportPadicPD p _) r
    (red _ _ h₁) (red _ _ h₂) (red _ _ h₃) (red _ _ h₄) (red _ _ h₆)

end Q484.Crystal

