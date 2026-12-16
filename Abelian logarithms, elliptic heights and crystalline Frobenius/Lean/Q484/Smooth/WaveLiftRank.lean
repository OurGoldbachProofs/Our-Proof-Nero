import Q484.Smooth.WaveActive
import Q484.Smooth.WaveInactive
import Q484.Compression.ProductRank

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 600000 in
theorem waveLiftRank {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*}
    {I : Type*} [Fintype I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (t : Fin (m*s) × Bool) (u : ℤ) (E : ∀ j, Matrix (Y j) (Y j) ℂ)
    (hi : ∀ j, j ≠ gridActive t → E j = 1) (r : ℕ)
    (he : ∀ j, j = gridActive t →
      (E j * (A j).submatrix id (f j) - (A j).submatrix id (f j) * cyclicShift N u).rank ≤ r) :
    (distinguishedLift e (piMatrix (waveTerm f A D t u)) -
      distinguishedLift e (piMatrix E)).rank ≤
      H * ∑ j, ((if j = gridActive t then r else 0) + (Fintype.card (Y j) - N)) *
        ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k) := by
  refine (distinguishedLift_rank_sub e _ _).trans (Nat.mul_le_mul_left H
    ((rank_piMatrix_difference _ _).trans (Finset.sum_le_sum ?_)))
  intro j _
  refine Nat.mul_le_mul_right _ ?_
  by_cases hj : j = gridActive t
  · rw [if_pos hj, waveTerm, if_pos hj]
    have h := waveActive_rank (f j) (A j) (D j) (hda j) (E j) u
    have hneg (B : Matrix (Y j) (Y j) ℂ) : (-B).rank ≤ B.rank := by
      simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right
        (-1 : Matrix (Y j) (Y j) ℂ) B
    rw [← neg_sub (E j)]
    exact (hneg _).trans (h.trans (Nat.add_le_add_right (he j hj) _))
  · rw [if_neg hj, zero_add, hi j hj, waveInactive f A D t u j hj (hda j) (had j)]

end Q484.Smooth
