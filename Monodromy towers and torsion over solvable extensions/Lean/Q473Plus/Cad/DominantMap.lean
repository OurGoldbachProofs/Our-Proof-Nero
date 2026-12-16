import Q473Plus.Effect.MIT04

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set

namespace Q473Plus.Cad

theorem dominant_map {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ}
    (Y : Set (Fin n → k)) (ξ : Fin n → L)
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ y ∈ Y, eval y P = 0)
    (a : Fin m → MvPolynomial (Fin n) k) (b : MvPolynomial (Fin n) k)
    (W : IntermediateField k L)
    (hw : W = IntermediateField.adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b))
    (hne : W ≠ ⊥) (hg : GeneralType k W) :
    ∃ e, Dominates e Y := by
  classical
  let e := max m (max b.totalDegree (Finset.univ.sup fun i => (a i).totalDegree))
  have hm : m ≤ e := le_max_left _ _
  have hb : b.totalDegree ≤ e := le_trans (le_max_left _ _) (le_max_right _ _)
  let A := fun i : Fin e => if h : i.val < m then a ⟨i.val,h⟩ else 0
  refine ⟨e,L,inferInstance,inferInstance,ξ,A,b,W,hξ,?_,hb,?_,hne,hg⟩
  · intro i
    unfold A
    split
    · exact (Finset.le_sup (f := fun j => (a j).totalDegree) (Finset.mem_univ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · simp
  · rw [hw]
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      apply IntermediateField.subset_adjoin k
      refine ⟨Fin.castLE hm i, ?_⟩
      simp [A, i.isLt]
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : i.val < m
      · apply IntermediateField.subset_adjoin k
        exact ⟨⟨i.val,h⟩,by simp [A,h]⟩
      · simp [A,h]

end Q473Plus.Cad
