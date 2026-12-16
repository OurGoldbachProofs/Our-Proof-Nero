import Mathlib

namespace Q473Plus.Effect.Swap

variable {J N T U K : Type} [Fintype J] [Fintype N] [Fintype U]
    [DecidableEq J] [DecidableEq N] [Field K]

theorem trace_conjugate (P : Matrix J N K) (Q : Matrix N J K)
    (h1 : Q * P = 1) (h2 : P * Q = 1) (A B : Matrix N N K)
    (X Y : Matrix J J K) (ha : P * A = X * P) (hb : P * B = Y * P) :
    (A * B).trace = (X * Y).trace := by
  calc
    _ = (Q * (P * (A * B))).trace := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = ((P * (A * B)) * Q).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc P, ha, Matrix.mul_assoc X, hb,
      Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem trace_expansion (Umat : Matrix T U K) (D : U → Matrix J J K)
    (H : Matrix U U K) (h : ∀ i j, (D i * D j).trace = H i j)
    (a b : T) :
    ((∑ i, Umat a i • D i) * (∑ j, Umat b j • D j)).trace =
      (Umat * H * Umat.transpose) a b := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, h, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Q473Plus.Effect.Swap
