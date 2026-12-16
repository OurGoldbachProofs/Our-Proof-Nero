import Q484.Compression.LocalShift
import Q484.Compression.BlockRank

namespace Q484.Compression

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem local_rank (A B M T : I → Matrix X X ℂ) (J d : ℕ)
    (h : ∀ i, J * (T i - A i * M i * B i).rank ≤ d * Fintype.card X) :
    J * (Matrix.blockDiagonal T - Matrix.blockDiagonal A * Matrix.blockDiagonal M *
      Matrix.blockDiagonal B).rank ≤ d * Fintype.card (X × I) := by
  have heq : Matrix.blockDiagonal T - Matrix.blockDiagonal A * Matrix.blockDiagonal M *
      Matrix.blockDiagonal B = Matrix.blockDiagonal (fun i => T i - A i * M i * B i) := by
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases hij : i = j <;> simp [Matrix.blockDiagonal,hij]
  rw [heq]
  refine (Nat.mul_le_mul_left J (rank_blockDiagonal_le _)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
  ring

theorem local_inverse (A B : I → Matrix X X ℂ) (h : ∀ i, A i * B i = 1) :
    Matrix.blockDiagonal A * Matrix.blockDiagonal B = 1 := by
  rw [← Matrix.blockDiagonal_mul]
  simp only [h]
  exact Matrix.blockDiagonal_one

end Q484.Compression

