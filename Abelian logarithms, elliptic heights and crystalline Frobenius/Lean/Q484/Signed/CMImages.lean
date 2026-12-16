import Q484.Crystal.ManyMarks
import Q484.Signed.CMUndo

namespace Q484.Signed

/-- Lines 3840–3875. The auxiliary curve may have arbitrary mixed
entries. Only the two within-block pullback formulas are needed. -/
theorem cm_marked_images {I F L : Type*} {ι : I → Type*}
    [Field F] [Field L] [Algebra F L]
    (l n μ : I → F) (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (Q : (Σ i, ι i) → L) (J : Sym2 (Σ i, ι i) → L)
    (hq : ∀ i j, Q ⟨i,j⟩ = algebraMap F L (l i) * q i j)
    (hh : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) = algebraMap F L (n i) * H i s(j,k) +
      algebraMap F L (l i) * algebraMap F L (μ i) * (q i j * q i k))
    (hx : AlgebraicIndependent F (Sum.elim Q J)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2) := by
  apply cm_undo l n μ hl hn q H
  convert Q484.Crystal.many_marks Q J hx using 1
  funext z
  rcases z with ⟨i, j | s⟩
  · exact (hq i j).symm
  · induction s using Sym2.inductionOn
    exact (hh i _ _).symm

end Q484.Signed
