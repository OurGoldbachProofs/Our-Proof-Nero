import Mathlib

namespace Q484.Compression

private theorem norm_entry_product {U V W : Type*} [Fintype V]
    (C : Matrix U V ℂ) (R : Matrix V W ℂ) (a b : ℝ)
    (hC : ∀ i j, ‖C i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ b) (x : U) (y : W) :
    ‖(C * R) x y‖ ≤ (Fintype.card V : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : V, a * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hC x i) (hR i y) (norm_nonneg _) ((norm_nonneg _).trans (hC x i))
    _ = _ := by simp

theorem block_entry_error {I J X : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (C : Matrix X (I × J) ℂ) (R : Matrix (I × J) X ℂ)
    (B B' : J → Matrix I I ℂ) (a b E : ℝ)
    (hC : ∀ i j, ‖C i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ b)
    (hB : ∀ j i k, ‖B' j i k - B j i k‖ ≤ E) (x y : X) :
    ‖(C * Matrix.blockDiagonal B' * R) x y - (C * Matrix.blockDiagonal B * R) x y‖ ≤
      (Fintype.card (I × J) : ℝ)^2 * a * b * E := by
  have h : ∀ i j, ‖(Matrix.blockDiagonal B' - Matrix.blockDiagonal B) i j‖ ≤ E := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases hj : j = l
    · subst l
      simpa [Matrix.blockDiagonal_apply] using hB j i k
    · have hE := (norm_nonneg _).trans (hB j i k)
      simpa [Matrix.blockDiagonal_apply, hj, Ne.symm hj] using hE
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (norm_entry_product _ R _ b (norm_entry_product C _ a E hC h) hR x y).trans ?_
  exact le_of_eq (by ring)

end Q484.Compression
