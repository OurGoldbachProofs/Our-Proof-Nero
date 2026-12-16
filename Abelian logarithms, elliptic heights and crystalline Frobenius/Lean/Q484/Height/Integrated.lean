import Q484.Height.MarkedCriterion
import Q484.Height.FromMarked
import Q484.Height.Descent
import Q484.Height.Sign

namespace Q484.Height
open Q484.Crystal

variable {I K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
  [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

def markedValues (q t : I → K) (g : Sym2 I → K) : MarkIndex I (Sym2 I) → K :=
  Sum.elim (fun p => if p.2 = 0 then q p.1 else t p.1) g

theorem joint_of_grids [Fintype (Col I (Sym2 I))] [DecidableEq (Col I (Sym2 I))]
    (q t : I → K) (g h : Sym2 I → K) (i j : Sym2 I → I)
    (a b : F) (ha : a ≠ 0)
    (formula : ∀ z, algebraMap F K (a^2) * h z =
      g z - t (i z) * (algebraMap F K a * q (j z)) -
      algebraMap F K b * (algebraMap F K a * q (i z)) * (algebraMap F K a * q (j z)))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (levels : HasMarkedGrids U (markedValues (fun k => algebraMap F K a * q k) t g)) :
    AlgebraicIndependent F (Sum.elim q h) := by
  have hm := marked_independent_of_grids F U _ levels
  let f : (I ⊕ I) ⊕ Sym2 I → MarkIndex I (Sym2 I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1))) Sum.inr
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  apply unscale_joint q h a ha
  refine fine_joint _ t g _ i j b formula ?_
  have he : markedValues (fun k => algebraMap F K a * q k) t g ∘ f =
      Sum.elim (Sum.elim (fun k => algebraMap F K a * q k) t) g := by
    funext z
    rcases z with (k | k) | k <;> simp [f, markedValues]
  rw [← he]
  exact hm.comp f hf

/-- Includes rank one. Its kernel block is empty and has determinant one. -/
theorem kernel_det_nonzero [Fintype I] [DecidableEq I]
    {q : Option I → K} {h : Sym2 (Option I) → K}
    (hi : AlgebraicIndependent F (Sum.elim q h)) :
    (Matrix.of (restrictedHeight q h)).det ≠ 0 := by
  cases isEmpty_or_nonempty I with
  | inl empty => simp [Matrix.det_isEmpty]
  | inr nonempty =>
    have ht := restricted_transcendental hi
    intro he
    rw [he] at ht
    exact ht (show IsIntegral (IntermediateField.adjoin F (Set.range q)) (0 : K) from
      isIntegral_zero).isAlgebraic

end Q484.Height
