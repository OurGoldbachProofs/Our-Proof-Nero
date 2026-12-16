import Q484.Corners.Lift

namespace Q484.TraceNext
open Q484.Corners Q484.Compression

variable (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    {X I B : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype B]
    (g : I ≃ B) (U : Matrix X (T × Y × I) ℂ) (V : Matrix (T × Y × I) X ℂ)
    (hcard : Fintype.card (T × Y × I) = Fintype.card X)

private theorem shiftRank (A : Matrix I I ℂ) :
    (registerShift T A).rank ≤ Fintype.card T * A.rank := by
  have hz : registerShift T (0 : Matrix I I ℂ) = 0 := by
    ext i j
    simp [registerShift]
  simpa only [hz, sub_zero] using registerShift_rank_sub T A 0

include hcard in
/-- Reindexing and the two passive registers preserve the relative rank
budget under a change of coordinates, even in dimension zero. -/
theorem liftRank (L : Matrix B B ℂ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : (L.rank : ℝ) ≤ κ * Fintype.card B) :
    ((U * registerShift T (registerShift Y (L.submatrix g g)) * V).rank : ℝ) ≤
      κ * Fintype.card X := by
  have hl : (U * registerShift T (registerShift Y (L.submatrix g g)) * V).rank ≤
      Fintype.card T * (Fintype.card Y * L.rank) := by
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    exact (shiftRank T _).trans (Nat.mul_le_mul_left _
      ((shiftRank Y _).trans (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le L g g))))
  refine (Nat.cast_le.mpr hl).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (Fintype.card T : ℝ) * (Fintype.card Y * (κ * Fintype.card B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
    _ = κ * Fintype.card (T × Y × I) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr g,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard.le) hκ

end Q484.TraceNext
