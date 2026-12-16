import Q484.Compression.MarkedBlock
import Q484.Compression.BlockRank

namespace Q484.Compression

variable {P η : Type*} [Fintype P] [Fintype η] [DecidableEq η]

theorem rank_markedBlock_le_rank (Q : Matrix P P ℂ) (k : η) :
    (markedBlock Q k).rank ≤ Q.rank := by
  unfold markedBlock
  refine (rank_blockDiagonal_le _).trans ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

theorem rank_markedBlock_le (Q : Matrix P P ℂ) (k : η) :
    (markedBlock Q k).rank ≤ Fintype.card P :=
  (rank_markedBlock_le_rank Q k).trans Q.rank_le_card_width

theorem sum_rank_markedBlock_le (Q : η → Matrix P P ℂ) :
    ∑ k, (markedBlock (Q k) k).rank ≤ Fintype.card (P × η) := by
  calc
    _ ≤ ∑ _k : η, Fintype.card P :=
      Finset.sum_le_sum fun k _ => rank_markedBlock_le (Q k) k
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

end Q484.Compression
