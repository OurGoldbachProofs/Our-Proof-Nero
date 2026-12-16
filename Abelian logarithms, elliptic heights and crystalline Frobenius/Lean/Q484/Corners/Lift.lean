import Q484.Corners.Cross
import Q484.Compression.LocalShift
import Q484.Compression.BlockRank

namespace Q484.Corners

open Q484.Compression Q484.Smooth

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- A passive register contributes one copy of the difference per state. -/
theorem registerShift_rank_sub {I : Type*} [Fintype I] (A B : Matrix I I ℂ) :
    (registerShift X A - registerShift X B).rank ≤ Fintype.card X * (A - B).rank := by
  have he : registerShift X A - registerShift X B =
      (Matrix.blockDiagonal (fun _ : X => A - B)).submatrix
        (Prod.swap : X × I → I × X) (Prod.swap : X × I → I × X) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;>
      simp [registerShift, Matrix.blockDiagonal_apply, h, Prod.swap]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans ?_
  simpa using rank_blockDiagonal_le (fun _ : X => A - B)

/-- The two passive registers preserve the relative cost of crossing a face. -/
theorem register_cross_grid_rank (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
    {N : ℕ} [NeZero N] (origin : W → R → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin)) (u : R → ℤ) (c : ℂ) :
    (registerShift X (registerShift Λ (globalMatrix N origin u c)) -
      registerShift X (registerShift Λ (insideMatrix W (shiftLetters N u) c))).rank * N ≤
      Fintype.card (X × Λ × W × (R → Fin N)) * ∑ r, (u r).natAbs := by
  have h := (registerShift_rank_sub X (registerShift Λ (globalMatrix N origin u c))
      (registerShift Λ (insideMatrix W (shiftLetters N u) c))).trans
    (Nat.mul_le_mul_left _ (registerShift_rank_sub Λ _ _))
  refine (Nat.mul_le_mul_right N h).trans ?_
  simpa only [Fintype.card_prod, Nat.mul_assoc] using
    Nat.mul_le_mul_left (Fintype.card X)
      (Nat.mul_le_mul_left (Fintype.card Λ) (cross_grid_rank origin disjoint u c))

end Q484.Corners
