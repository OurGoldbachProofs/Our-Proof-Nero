import Q484.Compression.BlockRank
import Q484.Compression.KronRank

namespace Q484.Compression
open scoped Kronecker

variable {I X Y P : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Y] [Fintype P]

theorem rank_blockDiagonal_sub_le (A B : I → Matrix X Y ℂ) :
    (Matrix.blockDiagonal A - Matrix.blockDiagonal B).rank ≤ ∑ i, (A i - B i).rank := by
  have he : Matrix.blockDiagonal A - Matrix.blockDiagonal B =
      Matrix.blockDiagonal (fun i => A i - B i) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases hij : i = j <;> simp [Matrix.blockDiagonal_apply,hij]
  rw [he]
  exact rank_blockDiagonal_le _

theorem rank_jetBlock_sub_le (B C : I → Matrix X X ℂ) (Q : I → Matrix P P ℂ) :
    (Matrix.blockDiagonal (fun i => B i ⊗ₖ Q i) -
      Matrix.blockDiagonal (fun i => C i ⊗ₖ Q i)).rank ≤
      ∑ i, (B i - C i).rank * Fintype.card P := by
  refine (rank_blockDiagonal_sub_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have he : B i ⊗ₖ Q i - C i ⊗ₖ Q i = (B i - C i) ⊗ₖ Q i := by
    ext x y
    change B i x.1 y.1 * Q i x.2 y.2 - C i x.1 y.1 * Q i x.2 y.2 =
      (B i x.1 y.1 - C i x.1 y.1) * Q i x.2 y.2
    rw [sub_mul]
  rw [he]
  exact (rank_kronecker_le _ _).trans
    (Nat.mul_le_mul_left _ (Matrix.rank_le_card_width _))

end Q484.Compression
