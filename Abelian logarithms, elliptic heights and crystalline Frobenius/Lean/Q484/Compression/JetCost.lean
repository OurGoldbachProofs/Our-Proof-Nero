import Q484.Compression.ModeCost
import Q484.Compression.JetMode

namespace Q484.Compression
open scoped Kronecker
open Q484.Tensor

variable {X Y P A I η : Type*} [Fintype X] [Fintype Y] [Fintype P]
  [Fintype A] [Fintype I] [DecidableEq X] [DecidableEq Y] [DecidableEq P]
  [DecidableEq A] [DecidableEq I]
  (E : I × A ≃ Y) (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)

theorem jet_passive_rank (s : Finset η)
    (B : η → Matrix X X ℂ) (C : η → Matrix Y Y ℂ) (Q : η → Matrix P P ℂ) :
    ((i ⊗ₖ (1 : Matrix P P ℂ)) * (∑ j ∈ s, B j ⊗ₖ Q j) *
      (p ⊗ₖ (1 : Matrix P P ℂ)) - (∑ j ∈ s, C j ⊗ₖ Q j)).rank ≤
      ∑ j ∈ s, (i * B j * p - C j).rank * (Q j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
      Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
    exact (rankSumBound _ _).trans (Nat.add_le_add (passive_rank_le i p (B j) (C j) (Q j)) ih)

theorem jet_mode_cost (T : Matrix (X × P) (X × P) ℂ) (s : Finset η)
    (B : η → Matrix X X ℂ) (d : η → A → ℂ) (Q : η → Matrix P P ℂ) :
    (modeLift E i P * T * modeReturn E p P -
      repeatedBlock I (Matrix.blockDiagonal fun a => ∑ j ∈ s, d j a • Q j)).rank ≤
      (T - ∑ j ∈ s, B j ⊗ₖ Q j).rank +
        ∑ j ∈ s, (i * B j * p - Matrix.diagonal (fun y => d j (E.symm y).2)).rank *
          (Q j).rank := by
  let U := modeLift E i P
  let V := modeReturn E p P
  rw [← sub_add_sub_cancel (U * T * V) (U * (∑ j ∈ s, B j ⊗ₖ Q j) * V)]
  refine (rankSumBound _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← jetModeBlocks_equiv E s d Q]
    exact (reindex_transport_rank _ _ _ _ _).trans
      (jet_passive_rank i p s B (fun j => Matrix.diagonal (fun y => d j (E.symm y).2)) Q)

end Q484.Compression
