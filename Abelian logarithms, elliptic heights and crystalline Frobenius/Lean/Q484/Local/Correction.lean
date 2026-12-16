import Mathlib

namespace Q484.Local

variable {K I J H D : Type*} [Field K] [DecidableEq D]

/-- Tensor a scalar matrix with the identity on the row coordinates. -/
def rowTensor (D : Type*) [DecidableEq D] (U : Matrix I J K) :
    Matrix (I × D) (J × D) K :=
  Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0

theorem rowTensor_mul [Fintype H] [Fintype D]
    (U : Matrix I H K) (V : Matrix H J K) :
    rowTensor D (U * V) = rowTensor D U * rowTensor D V := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : a = b
  · subst b
    simp [rowTensor, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
  · simp [rowTensor, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, h]

variable [Fintype I] [Fintype D] [Fintype H] [DecidableEq I]

/-- Paper lines 926–949. The loss is bounded by the interpolation dimension
times the dimension of one row, for any global approximation V. -/
theorem commonCorrection_rank (U : Matrix I H K) (V : Matrix H I K) :
    (1 - (1 - rowTensor D (U * V))).rank ≤ Fintype.card H * Fintype.card D := by
  rw [sub_sub_cancel, rowTensor_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_prod] using (rowTensor D U).rank_le_card_width)

/-- The local Lagrange coefficients reproduce identity rows on the
exceptional set. The array may have arbitrary entries within each block. -/
theorem commonCorrection_exceptional (U : Matrix I H K) (V : Matrix H I K)
    (A : Matrix (I × D) (I × D) K)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0)
    (i : I) (interp : ∀ j, (U * V) i j = (1 : Matrix I I K) i j)
    (a : D) (j : I × D) :
    (A * (1 - rowTensor D (U * V))) (i, a) j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨k, b⟩ _
  by_cases h : i = k
  · subst k
    rcases j with ⟨l, d⟩
    by_cases e : b = d <;>
      simp [Matrix.sub_apply, rowTensor, interp, Matrix.one_apply, e]
  · rw [block (i, a) (k, b) h, zero_mul]

end Q484.Local
