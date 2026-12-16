import Q484.Compression.OrbitWordRank

namespace Q484.Compression
open Q484.Tensor

variable {X Y L : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem compressed_perturb (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (B V : Matrix X X ℂ) (M : Matrix Y Y ℂ) :
    (i * V * p - M).rank ≤ (B - V).rank + (i * B * p - M).rank := by
  classical
  rw [← sub_add_sub_cancel (i * V * p) (i * B * p)]
  refine (rankSumBound _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← neg_sub B V, Matrix.mul_neg, ← Matrix.neg_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem orbit_perturb (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (B : L → Matrix X X ℂ) (M : List L → Matrix Y Y ℂ) (cost : L → ℕ)
    (h : ∀ w : List L, (i * (w.map B).prod * p - M w).rank ≤
      (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map cost).sum)
    (V : Matrix X X ℂ) (w : List L) :
    (i * V * p - M w).rank ≤ ((w.map B).prod - V).rank +
      ((if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map cost).sum) :=
  (compressed_perturb i p _ _ _).trans (Nat.add_le_add le_rfl (h w))

end Q484.Compression

