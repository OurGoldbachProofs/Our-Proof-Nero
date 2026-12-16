import Q484.Compression.PassiveRank
import Q484.Compression.ReindexRank
import Q484.Compression.ModeBlocks

noncomputable section
namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor

variable {X Y P A I : Type*} [Fintype X] [Fintype Y] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq Y] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]
  (E : I × A ≃ Y) (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)

def modeLift (P : Type*) [DecidableEq P] :=
  (i ⊗ₖ (1 : Matrix P P ℂ)).submatrix
    ((modeBlockEquiv I A P).trans (E.prodCongr (Equiv.refl P))) id

def modeReturn (P : Type*) [DecidableEq P] :=
  (p ⊗ₖ (1 : Matrix P P ℂ)).submatrix id
    ((modeBlockEquiv I A P).trans (E.prodCongr (Equiv.refl P)))

theorem mode_pair (h : p * i = 1) :
    modeReturn E p P * modeLift E i P = 1 :=
  reindex_retraction _ _ _ (kron_retraction i p 1 1 h (Matrix.one_mul _))

theorem mode_cost (T : Matrix (X × P) (X × P) ℂ)
    (B : Matrix X X ℂ) (d : A → ℂ) (Q : Matrix P P ℂ) :
    (modeLift E i P * T * modeReturn E p P -
      repeatedBlock I (Matrix.blockDiagonal fun a => d a • Q)).rank ≤
      (T - B ⊗ₖ Q).rank +
        (i * B * p - Matrix.diagonal (fun y => d (E.symm y).2)).rank * Fintype.card P := by
  let U := modeLift E i P
  let V := modeReturn E p P
  rw [← sub_add_sub_cancel (U * T * V) (U * (B ⊗ₖ Q) * V)]
  refine (rankSumBound _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← modeBlocks_equiv E d Q]
    exact (reindex_transport_rank _ _ _ _ _).trans
      (passive_rank i p B (fun y => d (E.symm y).2) Q)

end Q484.Compression
