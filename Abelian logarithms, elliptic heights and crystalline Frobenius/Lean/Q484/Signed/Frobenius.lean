import Q484.Crystal.MarkedFrobenius
import Q484.Signed.Integration

namespace Q484.Signed
open MvPolynomial Q484.Crystal

abbrev matrixField (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (T : Matrix (Fin 2) (Fin 2) L) :=
  IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))

/- §8, lines 3501–3521. Conditional on the geometric comparison and sampling
for the triangularly transformed marks, derive the two determinant values
and the transcendental ratio in the actual matrix field. -/
theorem signed_of_frobenius_sampling {ι F L : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [IsAlgClosed L] [Infinite L]
    (q : ι → L) (h : Sym2 ι → L)
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) L)
    (hB : B.det = 1) (hT : T = B⁻¹ * A.map (algebraMap F L) * B)
    (hsep : (A.map (algebraMap F L)).trace ^ 2 ≠ 4 * (A.map (algebraMap F L)).det)
    (sample : ∀ p : MvPolynomial ((ι ⊕ Sym2 ι) ⊕ (Fin 2 × Fin 2)) F,
      aeval (markedEntries (Sum.elim q h) B) p = 0 →
      ∀ (n : ι ⊕ Sym2 ι → L) (z : Fin 5 → L), aeval (markedEntries n (fiveShears z)) p = 0)
    {a b u v w z t : matrixField F T}
    (hu : u ≠ 0) (hw : w ≠ 0) (hb : b ≠ 0)
    (hd : u * z - v * w ≠ 0) (ht : t ≠ 0) :
    AlgebraicIndependent (matrixField F T) (fun i : Bool =>
      if i then signedRegulator q h t (signedSlope a b w z)
      else signedRegulator q h t (signedSlope a b u v)) ∧
    Transcendental (matrixField F T)
      ((u : L) * signedRegulator q h t (signedSlope a b u v) /
        ((w : L) * signedRegulator q h t (signedSlope a b w z))) := by
  have hi := marked_over_frobenius A (Sum.elim q h) B T hB hT hsep sample
  exact signed_regulators_of_marked (A := a) q h hi hu hw hb hd ht

end Q484.Signed
