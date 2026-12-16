import Q484.Crystal.RationalOrbit
import Q484.Crystal.Anchor

namespace Q484.Crystal
open MvPolynomial

theorem marked_over_frobenius_of_integer_tests {ι F K : Type*}
    [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (m : ι → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1)
    (hT : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (test : ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ,
      ∀ (n : ι → ℤ) (z : Fin 5 → ℤ),
      aeval (markedEntries (fun i => (n i : ℂ)) (fiveShears (fun i => (z i : ℂ)))) p ≠ 0 →
      aeval (markedEntries m B) p ≠ 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) m := by
  apply marked_over_frobenius_of_rationalSample A m B T hB hT hsep
  intro p hp n z
  by_contra h
  obtain ⟨a, b, hab⟩ := integralShearAnchor (K := K) p ⟨n, z, h⟩
  exact test p a b hab hp

end Q484.Crystal
