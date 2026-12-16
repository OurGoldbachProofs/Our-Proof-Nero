import Mathlib

namespace Q484.Compression

variable {X Y F : Type*} [Fintype X] [Fintype Y] [Fintype F]
    [DecidableEq X] [DecidableEq F] (f : X ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) (V W : Matrix X X ℂ)

theorem full_columns_inverse (hDA : D * A = 1) (hWV : W * V = 1) :
    (W * D.submatrix f id) * (A.submatrix id f * V) = 1 := by
  have h : D.submatrix f id * A.submatrix id f = 1 := by
    ext i j
    change (D * A) (f i) (f j) = (1 : Matrix X X ℂ) i j
    rw [hDA]
    simp [Matrix.one_apply]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.submatrix f id), h, Matrix.one_mul, hWV]

theorem full_columns_bounds {B : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ B)
    (hD : ∀ i j, ‖D i j‖ ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ 1) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    (∀ i j, ‖(W * D.submatrix f id) i j‖ ≤ Fintype.card X * B) ∧
    (∀ i j, ‖(A.submatrix id f * V) i j‖ ≤ Fintype.card X * B) := by
  have bound (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ B) :
      ‖∑ x, u x‖ ≤ Fintype.card X * B := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun x => ‖u x‖)
      (g := fun _ => B) (fun x _ => hu x)
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    apply bound
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hW i x)).trans (hD (f x) j)
  · intro i j
    rw [Matrix.mul_apply]
    apply bound
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hV x j)).trans (hA i (f x))

end Q484.Compression
