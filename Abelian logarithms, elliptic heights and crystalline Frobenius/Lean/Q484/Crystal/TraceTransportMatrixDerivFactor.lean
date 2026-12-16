import Q484.Crystal.TraceTransportDualEval
import Q484.Crystal.PDSplitDerivation

namespace Q484.Crystal

theorem trace_transport_matrix_deriv_factor {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {I J : Ideal R} (h : I ≤ J)
    (d : Derivation ℤ_[p] R R) (di : Derivation ℤ_[p] (R ⧸ I) (R ⧸ I))
    (dj : Derivation ℤ_[p] (R ⧸ J) (R ⧸ J))
    (hi : ∀ x, di (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (d x))
    (hj : ∀ x, dj (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (d x)) :
    (traceDualMap (Ideal.Quotient.factor h)).comp (splitGraph di) =
      (splitGraph dj).comp (Ideal.Quotient.factor h) := by
  apply RingHom.ext
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  apply TrivSqZeroExt.ext
  · rfl
  · change Ideal.Quotient.factor h (di (Ideal.Quotient.mk I x)) =
      dj (Ideal.Quotient.factor h (Ideal.Quotient.mk I x))
    rw [hi,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk,hj]

end Q484.Crystal
