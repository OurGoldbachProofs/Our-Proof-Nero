import Q484.Crystal.Frame
import Q484.Crystal.MarkedFrobenius
import Q484.Height.Fine

namespace Q484.Crystal

open MvPolynomial

variable {ι F L : Type*} [Field F] [Field L] [Algebra F L]

def packMarks (q t : ι → L) (g : Sym2 ι → L) : MarkIndex ι (Sym2 ι) → L :=
  Sum.elim (fun p => if p.2 = 0 then q p.1 else t p.1) g

private theorem unpackMarks (q t : ι → L) (g : Sym2 ι → L)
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

/-- §7 to §8, including the change of height conventions from §6.
The homogeneous test is on the full system of columns before that change. -/
theorem fine_over_frame [IsAlgClosed L] [Infinite L]
    (q t : ι → L) (g h : Sym2 ι → L) (i j : Sym2 ι → ι)
    (A : Matrix (Fin 2) (Fin 2) F) (U B T : Matrix (Fin 2) (Fin 2) L)
    (b : IntermediateField.adjoin F (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2)))
    (formula : ∀ z, h z = g z - t (i z) * q (j z) - (b : L) * q (i z) * q (j z))
    (hU : U.det ≠ 0) (hB : B.det = 1) (hT : T = B⁻¹ * A.map (algebraMap F L) * B)
    (hsep : (A.map (algebraMap F L)).trace ^ 2 ≠ 4 * (A.map (algebraMap F L)).det)
    (test : ∀ (k : ℕ) (p : MvPolynomial (Col ι (Sym2 ι)) F), p.IsHomogeneous (2*k) →
      aeval (rawFrame U B (packMarks q t g)) p = 0 →
      ∀ (n : MarkIndex ι (Sym2 ι) → L) (z : Fin 5 → L),
        aeval (rawFrame U (fiveShears z) n) p = 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) (Sum.elim q h) := by
  have hi := marked_over_frobenius A (packMarks q t g) B T hB hT hsep
    (frame_sample F U B _ hU hB test)
  exact Q484.Height.fine_joint q t g h i j b formula (unpackMarks q t g hi)

end Q484.Crystal
