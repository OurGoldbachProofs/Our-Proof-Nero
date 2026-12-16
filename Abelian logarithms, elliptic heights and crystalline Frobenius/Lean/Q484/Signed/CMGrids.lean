import Q484.Height.MarkedCriterion
import Q484.Crystal.FineField

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Readout Q484.Criterion

/-- Extract the two marked coordinate families and the unordered symmetric
    entries from the grid criterion, keeping the full joint independence. -/
theorem cmGrids {ι K : Type} [Field K] [CharZero K]
    [Fintype (Col ι (Sym2 ι))] [DecidableEq (Col ι (Sym2 ι))]
    (F : Type) [Field F] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (q t : ι → K) (g : Sym2 ι → K)
    (levels : HasMarkedGrids U (packMarks q t g)) :
    AlgebraicIndependent F (Sum.elim (Sum.elim q t) g) := by
  have h := marked_independent_of_grids F U (packMarks q t g) levels
  let f : (ι ⊕ ι) ⊕ Sym2 ι → MarkIndex ι (Sym2 ι) :=
    Sum.elim (Sum.elim (fun i => Sum.inl (i,0)) (fun i => Sum.inl (i,1))) Sum.inr
  have hf : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) <;> simp [f]
  have he : packMarks q t g ∘ f = Sum.elim (Sum.elim q t) g := by
    funext z
    rcases z with (i | i) | i <;> simp [f, packMarks]
  rw [← he]
  exact h.comp f hf

end Q484.Signed
