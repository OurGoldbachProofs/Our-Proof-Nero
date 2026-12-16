import Mathlib

namespace Q484.Compression

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem orbit_change_rect {Z : Type*} [Fintype Z] [DecidableEq Z] (e : Z ≃ Y) (C : Matrix X Z ℂ) (R : Matrix Z X ℂ)
    (hRC : R * C = 1) (hCR : C * R = 1) :
    ∃ U : Matrix Y X ℂ, ∃ W : Matrix X Y ℂ, W * U = 1 ∧
      ∀ A : Matrix Z Z ℂ, U * (C * A * R) * W = A.submatrix e.symm e.symm := by
  refine ⟨R.submatrix e.symm id, C.submatrix id e.symm, ?_, ?_⟩
  · rw [← hCR]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact e.symm.sum_comp (fun k => C i k * R k j)
  · intro A
    change (R * (C * A * R) * C).submatrix e.symm e.symm = _
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hRC, Matrix.one_mul,
      Matrix.mul_assoc A, hRC, Matrix.mul_one]

end Q484.Compression

