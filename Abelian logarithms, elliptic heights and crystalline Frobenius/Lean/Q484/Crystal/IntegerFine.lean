import Q484.Crystal.IntegerOrbit
import Q484.Crystal.FineField

namespace Q484.Crystal
open MvPolynomial
variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem unpackIntegerMarks (q t : ι → L) (g : Sym2 ι → L)
    (h : AlgebraicIndependent F (packMarks q t g)) :
    AlgebraicIndependent F (Sum.elim (Sum.elim q t) g) := by
  let f : (ι ⊕ ι) ⊕ Sym2 ι → MarkIndex ι (Sym2 ι) :=
    Sum.elim (Sum.elim (fun i => Sum.inl (i,0)) (fun i => Sum.inl (i,1))) Sum.inr
  have hf : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp [f]
  have he : packMarks q t g ∘ f = Sum.elim (Sum.elim q t) g := by
    funext z
    rcases z with (i | i) | i <;> simp [f, packMarks]
  rw [← he]
  exact h.comp f hf

theorem fine_over_integer_tests [IsAlgClosed L] [CharZero F] [CharZero L]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F L]
    (q t : ι → L) (g h : Sym2 ι → L) (i j : Sym2 ι → ι)
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) L)
    (b : IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2)))
    (formula : ∀ z, h z = g z - t (i z) * q (j z) - (b : L) * q (i z) * q (j z))
    (hB : B.det = 1) (hT : T = B⁻¹ * A.map (algebraMap F L) * B)
    (hsep : (A.map (algebraMap F L)).trace ^ 2 ≠ 4 * (A.map (algebraMap F L)).det)
    (test : ∀ p : MvPolynomial (MarkIndex ι (Sym2 ι) ⊕ (Fin 2 × Fin 2)) ℚ,
      ∀ (n : MarkIndex ι (Sym2 ι) → ℤ) (z : Fin 5 → ℤ),
      aeval (markedEntries (fun i => (n i : ℂ)) (fiveShears (fun i => (z i : ℂ)))) p ≠ 0 →
      aeval (markedEntries (packMarks q t g) B) p ≠ 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) (Sum.elim q h) := by
  have hi := marked_over_frobenius_of_integer_tests A (packMarks q t g) B T hB hT hsep test
  exact Q484.Height.fine_joint q t g h i j b formula (unpackIntegerMarks q t g hi)

end Q484.Crystal
