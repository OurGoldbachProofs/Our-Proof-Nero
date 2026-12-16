import Mathlib

namespace Q473Plus.Effect.Coleman

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- In an integral basis adapted to the projection, self-adjointness
kills the off-diagonal block. -/
theorem corner_disc_dvd (A : Matrix n n ℤ) (B : Matrix k k ℤ)
    (M : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (left : ∀ i j, M (.inl i) (.inl j) = A i j)
    (right : ∀ i j, M (.inr i) (.inr j) = B i j)
    (orth : ∀ i j, M (.inr i) (.inl j) = 0) :
    A.det.natAbs ∣ M.det.natAbs := by
  have h : M = Matrix.fromBlocks A (M.submatrix Sum.inl Sum.inr) 0 B := by
    ext i j
    cases i <;> cases j
    · exact left _ _
    · rfl
    · exact orth _ _
    · exact right _ _
  rw [h, Matrix.det_fromBlocks_zero₂₁, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- Columns of T are the independent short vectors in the integral
basis. S is the integral matrix of the involution. -/
theorem short_gram_disc_dvd (M S T : Matrix n n ℤ) :
    M.det.natAbs ∣ ((S * T).transpose * M * T).det.natAbs := by
  rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem corner_disc_le_short_gram (A : Matrix n n ℤ) (B : Matrix k k ℤ)
    (M S T : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (left : ∀ i j, M (.inl i) (.inl j) = A i j)
    (right : ∀ i j, M (.inr i) (.inr j) = B i j)
    (orth : ∀ i j, M (.inr i) (.inl j) = 0)
    (regular : ((S * T).transpose * M * T).det ≠ 0) :
    A.det.natAbs ≤ ((S * T).transpose * M * T).det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr regular)
    ((corner_disc_dvd A B M left right orth).trans (short_gram_disc_dvd M S T))

theorem orth_of_projection {R : Type*} [Ring R] (tr : R →+ ℤ)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x)) (e x y : R)
    (hx : e * x * e = 0) (hy : e * y * e = y) : tr (x * y) = 0 := by
  calc
    tr (x * y) = tr (x * (e * y * e)) := congrArg (fun z => tr (x * z)) hy.symm
    _ = tr ((x * (e * y)) * e) := by rw [mul_assoc x (e * y) e]
    _ = tr (e * (x * (e * y))) := cyclic _ _
    _ = tr (e * x * e * y) := by simp only [mul_assoc]
    _ = 0 := by rw [hx, zero_mul, map_zero]

end Q473Plus.Effect.Coleman
