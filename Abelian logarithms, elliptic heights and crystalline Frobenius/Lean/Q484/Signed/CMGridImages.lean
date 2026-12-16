import Q484.Signed.CMImages
import Q484.Signed.CMGrids

namespace Q484.Signed
open Q484.Crystal Q484.Height

/-- A fixed finite set of representatives with their images on one
auxiliary curve. The grid data refer to the actual normalized marks. -/
theorem cm_images_of_grids {I F L : Type} {ι : I → Type}
    [Field F] [Field L] [Algebra F L] [CharZero F] [CharZero L]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F L]
    [Fintype (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (Sym2 (Σ i, ι i)))]
    (l n μ : I → F) (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (Q t : (Σ i, ι i) → L) (g J : Sym2 (Σ i, ι i) → L)
    (hq : ∀ i j, Q ⟨i,j⟩ = algebraMap F L (l i) * q i j)
    (hh : ∀ i j k, J s(⟨i,j⟩,⟨i,k⟩) = algebraMap F L (n i) * H i s(j,k) +
      algebraMap F L (l i) * algebraMap F L (μ i) * (q i j * q i k))
    (a b : Sym2 (Σ i, ι i) → (Σ i, ι i)) (c : F)
    (formula : ∀ z, J z = g z - t (a z) * Q (b z) -
      algebraMap F L c * Q (a z) * Q (b z))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (levels : HasMarkedGrids U (packMarks Q t g)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2) :=
  cm_marked_images l n μ hl hn q H Q J hq hh
    (fine_joint Q t g J a b c formula (cmGrids F U Q t g levels))

end Q484.Signed
