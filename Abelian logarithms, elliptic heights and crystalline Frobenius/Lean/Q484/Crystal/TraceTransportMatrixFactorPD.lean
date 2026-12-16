import Q484.Crystal.TraceTransportPadicPD

namespace Q484.Crystal

theorem trace_transport_matrix_factor_pd (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {I J : Ideal R} (h : I ≤ J) :
    (traceTransportPadicPD p (R ⧸ I)).IsDPMorphism (traceTransportPadicPD p (R ⧸ J))
      (Ideal.Quotient.factor h) := by
  apply DividedPowers.IsDPMorphism.of_comp (PadicInt.dividedPowers p)
    (traceTransportPadicPD p (R ⧸ I)) (traceTransportPadicPD p (R ⧸ J))
    (algebraMap ℤ_[p] (R ⧸ I)) (Ideal.Quotient.factor h)
    (trace_transport_p_ideal p (R ⧸ I)) (trace_transport_padic_compat p (R ⧸ I))
  have e : (Ideal.Quotient.factor h).comp (algebraMap ℤ_[p] (R ⧸ I)) =
      algebraMap ℤ_[p] (R ⧸ J) := by
    apply RingHom.ext
    intro x
    exact Ideal.Quotient.factor_mk h (algebraMap ℤ_[p] R x)
  rw [e]
  exact trace_transport_padic_compat p (R ⧸ J)

end Q484.Crystal
