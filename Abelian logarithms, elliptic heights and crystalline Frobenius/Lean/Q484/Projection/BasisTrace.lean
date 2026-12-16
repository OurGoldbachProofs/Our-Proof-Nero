import Q484.Projection.Basis
import Q484.Projection.Regular

namespace Q484.Projection

attribute [local instance] FractionRing.liftAlgebra

theorem fraction_trace_basis (R B : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CharZero R] [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (FractionRing R) (FractionRing B))
      (w : Fin n → B) (A : Matrix (Fin n) (Fin n) R),
      (∀ i, algebraMap B (FractionRing B) (w i) = b i) ∧ A.det ≠ 0 ∧
      (algebraMap R (FractionRing R)).mapMatrix A = Algebra.traceMatrix (FractionRing R) b := by
  obtain ⟨n, b, w, hw⟩ := fractionBasis R B
  have : FiniteDimensional (FractionRing R) (FractionRing B) := (fractionTower R B).2.2
  obtain ⟨A, hd, hA, _⟩ := regular_trace_data (R := R) b w hw
  exact ⟨n, b, w, A, hw, hd, hA⟩

end Q484.Projection
