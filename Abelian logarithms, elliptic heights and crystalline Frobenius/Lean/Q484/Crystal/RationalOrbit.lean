import Q484.Crystal.RationalDescent
import Q484.Crystal.MarkedFrobenius

namespace Q484.Crystal

open MvPolynomial

/-- §7 to §8. A rational sampling test for the double frame suffices even
when its constant endomorphism matrix is defined over an algebraic extension. -/
theorem marked_over_frobenius_of_rationalSample {ι F K : Type*}
    [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (m : ι → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1)
    (hT : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (sample : ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) m :=
  marked_over_frobenius A m B T hB hT hsep (rationalSample_extend F m B hB sample)

end Q484.Crystal
