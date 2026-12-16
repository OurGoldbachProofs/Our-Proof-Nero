import Q484.Crystal.Generic
import Q484.Crystal.Joint

namespace Q484.Crystal

open MvPolynomial

/-- Conditional bridge from the sampling step of §7 to the matrix coefficient
field used in §8. The geometric construction and sampling still have to supply
the matrix identity, separability and the vanishing test on the five shears. -/
theorem marked_over_frobenius {ι F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Infinite K]
    (A : Matrix (Fin 2) (Fin 2) F) (m : ι → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1)
    (hT : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (sample : ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) m := by
  subst T
  exact joint_algebraicIndependent F m _ (frobenius_markings A m B hB hsep sample)

end Q484.Crystal
