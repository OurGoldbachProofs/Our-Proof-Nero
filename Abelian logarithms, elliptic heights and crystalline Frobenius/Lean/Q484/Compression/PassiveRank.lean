import Q484.Compression.KronBasis
import Q484.Compression.KronRank
import Q484.Compression.Projection

namespace Q484.Compression
open scoped Kronecker

variable {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P]
  [DecidableEq P] (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)

theorem passive_rank_le (B : Matrix X X ℂ) (D : Matrix Y Y ℂ) (Q : Matrix P P ℂ) :
    ((i ⊗ₖ (1 : Matrix P P ℂ)) * (B ⊗ₖ Q) * (p ⊗ₖ (1 : Matrix P P ℂ)) -
      (D ⊗ₖ Q)).rank ≤ (i * B * p - D).rank * Q.rank := by
  rw [kron_transport, Matrix.one_mul, Matrix.mul_one]
  have h : ((i * B * p) ⊗ₖ Q) - (D ⊗ₖ Q) = (i * B * p - D) ⊗ₖ Q := by
    ext a b
    exact (sub_mul ((i * B * p) a.1 b.1) (D a.1 b.1) (Q a.2 b.2)).symm
  rw [h]
  exact rank_kronecker_le _ _

variable [DecidableEq Y]

theorem passive_rank (B : Matrix X X ℂ) (d : Y → ℂ) (Q : Matrix P P ℂ) :
    ((i ⊗ₖ (1 : Matrix P P ℂ)) * (B ⊗ₖ Q) * (p ⊗ₖ (1 : Matrix P P ℂ)) -
      (Matrix.diagonal d ⊗ₖ Q)).rank ≤
      (i * B * p - Matrix.diagonal d).rank * Fintype.card P :=
  (passive_rank_le i p B _ Q).trans (Nat.mul_le_mul_left _ Q.rank_le_card_width)

theorem passive_padding_rank [DecidableEq X] (hp : p * i = 1) (Q : Matrix P P ℂ) :
    ((i ⊗ₖ (1 : Matrix P P ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ Q) *
      (p ⊗ₖ (1 : Matrix P P ℂ)) - ((1 : Matrix Y Y ℂ) ⊗ₖ Q)).rank ≤
      (Fintype.card Y - Fintype.card X) * Fintype.card P := by
  have h := passive_rank_le i p 1 1 Q
  rw [Matrix.mul_one, rank_projection_sub_one i p hp] at h
  exact h.trans (Nat.mul_le_mul_left _ Q.rank_le_card_width)

end Q484.Compression
