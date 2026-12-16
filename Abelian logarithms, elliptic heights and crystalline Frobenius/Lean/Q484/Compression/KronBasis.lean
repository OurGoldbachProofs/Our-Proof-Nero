import Mathlib

namespace Q484.Compression
open scoped Kronecker

variable {X Y Z R : Type*}

theorem kron_diagonal [DecidableEq Y] [DecidableEq R] (a : Y → ℂ) (b : R → ℂ) :
    Matrix.diagonal a ⊗ₖ Matrix.diagonal b =
      Matrix.diagonal (fun p : Y × R => a p.1 * b p.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [Matrix.kronecker_apply, Matrix.diagonal_apply, hi, hj]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]

theorem kron_retraction [DecidableEq X] [DecidableEq Z]
    (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (j : Matrix R Z ℂ) (q : Matrix Z R ℂ)
    (h : p * i = 1) (k : q * j = 1) :
    (p ⊗ₖ q) * (i ⊗ₖ j) = 1 := by
  rw [← Matrix.mul_kronecker_mul, h, k]
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases ha : a = c <;> by_cases hb : b = d <;>
    simp [Matrix.kronecker_apply, Matrix.one_apply, ha, hb]

theorem kron_transport (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (j : Matrix R Z ℂ) (q : Matrix Z R ℂ)
    (A : Matrix X X ℂ) (B : Matrix Z Z ℂ) :
    (i ⊗ₖ j) * (A ⊗ₖ B) * (p ⊗ₖ q) =
      (i * A * p) ⊗ₖ (j * B * q) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem kron_transport_diagonal [DecidableEq Y] [DecidableEq R]
    (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (j : Matrix R Z ℂ) (q : Matrix Z R ℂ)
    (A : Matrix X X ℂ) (B : Matrix Z Z ℂ)
    (a : Y → ℂ) (b : R → ℂ)
    (h : i * A * p = Matrix.diagonal a) (k : j * B * q = Matrix.diagonal b) :
    (i ⊗ₖ j) * (A ⊗ₖ B) * (p ⊗ₖ q) =
      Matrix.diagonal (fun t : Y × R => a t.1 * b t.2) := by
  rw [kron_transport, h, k, kron_diagonal]

end Q484.Compression
