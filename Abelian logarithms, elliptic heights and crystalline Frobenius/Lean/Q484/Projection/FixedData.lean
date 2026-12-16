import Q484.Projection.Normalization
import Q484.Projection.BasisTrace

namespace Q484.Projection

attribute [local instance] FractionRing.liftAlgebra

theorem fixed_data (F B : Type) [Field F] [CharZero F] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra.FiniteType F B] :
    ∃ (d n : ℕ) (_ : Algebra (MvPolynomial (Fin d) F) B)
      (_ : IsScalarTower F (MvPolynomial (Fin d) F) B)
      (_ : FaithfulSMul (MvPolynomial (Fin d) F) B)
      (_ : Module.Finite (MvPolynomial (Fin d) F) B)
      (b : Module.Basis (Fin n) (FractionRing (MvPolynomial (Fin d) F)) (FractionRing B))
      (w : Fin n → B) (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) F)),
      (∀ i, algebraMap B (FractionRing B) (w i) = b i) ∧ A.det ≠ 0 ∧
      (algebraMap (MvPolynomial (Fin d) F) (FractionRing (MvPolynomial (Fin d) F))).mapMatrix A =
        Algebra.traceMatrix (FractionRing (MvPolynomial (Fin d) F)) b := by
  obtain ⟨d, alg, tower, faithful, finite⟩ := exists_normalization F B
  obtain ⟨n, b, w, A, h⟩ := fraction_trace_basis (MvPolynomial (Fin d) F) B
  exact ⟨d, n, alg, tower, faithful, finite, b, w, A, h⟩

end Q484.Projection
