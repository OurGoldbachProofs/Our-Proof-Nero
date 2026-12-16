import Q484.Compression.Columns
import Q484.Compression.Faces

namespace Q484.Compression

variable {ι I K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Lines 700–712, before normalizing by padded dimension. -/
theorem padded_rank_bound (n : ι → ℕ) (δ : ι → ℤ) (r : ℕ)
    (hn : ∀ i, 0 < n i)
    (A B : Matrix I (Fin r × faceBox n) K)
    (agree : ∀ j ∉ paddedExceptions n δ r, ∀ i, A i j = B i j) :
    (A - B).rank ≤ Fintype.card (faceBox n) +
      r * ∑ i, ((δ i).natAbs * Fintype.card (faceBox n) / n i) :=
  (rank_sub_le_bad_card A B _ agree).trans (padded_face_count n δ r hn)

/-- One of the r rectangles is charged in full. Each signed shift contributes
at most its absolute size divided by the corresponding side length. -/
theorem padded_rank_fraction (n : ι → ℕ) (δ : ι → ℤ) (r : ℕ)
    (hn : ∀ i, 0 < n i) (hr : 0 < r)
    (A B : Matrix I (Fin r × faceBox n) K)
    (agree : ∀ j ∉ paddedExceptions n δ r, ∀ i, A i j = B i j) :
    ((A - B).rank : ℝ) / Fintype.card (Fin r × faceBox n) ≤
      1 / (r : ℝ) + ∑ i, ((δ i).natAbs : ℝ) / n i := by
  letI : Nonempty (faceBox n) := ⟨fun i => ⟨0, hn i⟩⟩
  have hc : 0 < (Fintype.card (faceBox n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (faceBox n))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos hr' hc)).mpr
  have bound := Nat.cast_le (α := ℝ) |>.mpr (padded_rank_bound n δ r hn A B agree)
  refine bound.trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_mul, Finset.sum_mul]
  apply add_le_add
  · rw [← mul_assoc, one_div, inv_mul_cancel₀ hr'.ne', one_mul]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 < (n i : ℝ) := by exact_mod_cast hn i
    have h : (((δ i).natAbs * Fintype.card (faceBox n) / n i : ℕ) : ℝ) *
        n i ≤ ((δ i).natAbs : ℝ) * Fintype.card (faceBox n) := by
      exact_mod_cast Nat.div_mul_le_self ((δ i).natAbs * Fintype.card (faceBox n)) (n i)
    rw [div_mul_eq_mul_div, le_div_iff₀ hi, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hr'.le).trans_eq (by ring)

end Q484.Compression
