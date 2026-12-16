import Q473Plus.Effect.Swap

namespace Q473Plus.Effect.Swap

variable {I J T U K : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype T] [Fintype U] [Field K]

theorem polynomial_intertwines (S : Matrix I I K) (D : Matrix J J K)
    (P : Matrix J I K) (h : P * S = D * P) (n : ℕ) :
    P * swapPoly S n = swapPoly D n * P := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [swapPoly, swapPoly]
    split
    · exact h
    · rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h,
        Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem transport_zero (S : Matrix I I K) (D : Matrix J J K)
    (P : Matrix J I K) (Q : Matrix I J K) (inv : Q * P = 1)
    (h : P * S = D * P) (n : ℕ) (hz : swapPoly D n = 0) :
    swapPoly S n = 0 := by
  calc
    _ = (Q * P) * swapPoly S n := by rw [inv, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, polynomial_intertwines S D P h,
      hz, Matrix.zero_mul, Matrix.mul_zero]

/-- An inverse change of coordinates on a basis and its dual preserves
    each coefficient of the tensor of the identity. -/
theorem dual_change [DecidableEq U] (A : Matrix T U K) (B : Matrix U T K) (inv : B * A = 1)
    (x y : U → K) :
    ∑ t, (∑ u, A t u * x u) * (∑ v, B v t * y v) = ∑ u, x u * y u := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  calc
    _ = ∑ v, (B * A) u v * (x v * y u) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by simp [inv, Matrix.one_apply]

end Q473Plus.Effect.Swap
