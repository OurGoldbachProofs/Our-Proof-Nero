import Q484.Smooth.BlockFlatten
import Q484.Compression.MarkedBlock

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

private theorem passive_one_entry {I T : Type*} [DecidableEq I]
    (A : Matrix T T ℂ) (ha : ∀ x y, ‖A x y‖ ≤ 1) (x y : I × T) :
    ‖((1 : Matrix I I ℂ) ⊗ₖ A) x y‖ ≤ 1 := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]
    exact ha _ _
  · simp

theorem passive_shift_entry {R : Type*} [Fintype R] [DecidableEq R]
    (N : ℕ) [NeZero N] (Y D W : Type*) [DecidableEq Y] [DecidableEq D]
    [DecidableEq W] (b : R → ℤ) (x y : Y × D × W × (R → Fin N)) :
    ‖((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix D D ℂ) ⊗ₖ blockShiftLetter N W b)) x y‖ ≤ 1 := by
  refine passive_one_entry _ (fun u v => passive_one_entry _ ?_ u v) x y
  intro i j
  rw [blockShiftLetter, Matrix.submatrix_apply, Matrix.one_apply]
  split <;> simp

theorem passive_marked_entry {Y η : Type*} [DecidableEq η] {B : ℝ}
    (Q : Matrix Y Y ℂ) (p : η) (hB : 1 ≤ B) (hQ : ∀ x y, ‖Q x y‖ ≤ B)
    (x y : Y × η) : ‖markedBlock Q p x y‖ ≤ B := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  rw [markedBlock_apply]
  have h : (0 : ℝ) ≤ B := zero_le_one.trans hB
  split
  · split
    · exact hQ _ _
    · simpa only [norm_zero] using h
  · simpa only [norm_zero] using h

end Q484.Compression
