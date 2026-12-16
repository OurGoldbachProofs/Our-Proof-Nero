import Mathlib

namespace Q484.Signed
universe u

theorem cm_algebraic_trdeg {F : Type*} {K E : Type u}
    [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E] [Algebra F E]
    [IsScalarTower F K E] [Algebra.IsAlgebraic K E]
    (hk : Algebra.trdeg F K ≤ 1) : Algebra.trdeg F E ≤ 1 := by
  have hz : Algebra.trdeg K E = 0 := by
    let _ : Algebra.IsAlgebraic (Algebra.adjoin K (∅ : Set E)) E :=
      Algebra.IsAlgebraic.extendScalars (algebraMap K (Algebra.adjoin K (∅ : Set E))).injective
    apply le_antisymm
    · simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K (∅ : Set E)
    · exact zero_le
  rw [← trdeg_add_eq F K (A := E), hz, add_zero]
  exact hk

theorem cm_closure_trdeg {F L : Type*} [Field F] [Field L] [Algebra F L]
    (D : IntermediateField F L) (hd : Algebra.trdeg F D ≤ 1) :
    Algebra.trdeg F (algebraicClosure D L) ≤ 1 :=
  cm_algebraic_trdeg hd

end Q484.Signed


