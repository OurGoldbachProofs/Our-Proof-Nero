import Q484.Local.Correction
import Q484.Local.Replacement

namespace Q484.Local

variable {K I D H : Type*} [NormedField K] [Fintype I] [Fintype D]
  [Fintype H] [DecidableEq I] [DecidableEq D]

/-- Allow independent interpolation dimensions on two partitions. The
discrepancy on unused rows is recorded separately as a rank loss.
The matrices are written after returning to a common indexing. -/
theorem corrected_sample_block
    (U : Matrix I H K) (V : Matrix H I K) {J : Type*} [Fintype J]
    (U' : Matrix I J K) (V' : Matrix J I K)
    (A original sample lift : Matrix (I × D) (I × D) K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ε : ℝ) (unused : ℕ)
    (hu : (A - original).rank ≤ unused)
    (hr : lift.rank ≤ (A * (1 - rowTensor D (U * V)) - original +
      sample * rowTensor D (U' * V')).rank)
    (ht : ∀ i j, ‖(original - sample) i j‖ ≤ ε)
    (he : ∀ i j, ‖(A * (1 - rowTensor D (U * V)) - original +
      sample * rowTensor D (U' * V') - lift) i j‖ ≤ ε) :
    lift.rank ≤ unused + Fintype.card H * Fintype.card D +
      Fintype.card J * Fintype.card D ∧
    ∀ i j, ‖(A * (1 - rowTensor D (U * V)) -
      (sample * (1 - rowTensor D (U' * V')) + lift)) i j‖ ≤ ε := by
  apply replacement_bounds _ original _ _ _ ultra ε
    (unused + Fintype.card H * Fintype.card D) (Fintype.card J * Fintype.card D)
  · rw [show A * (1 - rowTensor D (U * V)) - original =
        (A - original) + (-A) * rowTensor D (U * V) by
          rw [mul_sub, mul_one, neg_mul]; abel]
    apply (Q484.Tensor.rankSumBound _ _).trans
    apply Nat.add_le_add hu
    apply (Matrix.rank_mul_le_right _ _).trans
    simpa only [sub_sub_cancel] using (commonCorrection_rank (D := D) U V)
  · exact commonCorrection_rank U' V'
  · simpa only [sub_sub_cancel] using hr
  · exact ht
  · simpa only [sub_sub_cancel] using he

end Q484.Local


