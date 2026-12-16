import Mathlib

namespace Q484.Smooth

open scoped Kronecker

variable {A B F : Type*} [DecidableEq F]

theorem jetLabel_support (Q : F → Matrix A A ℂ) (i j : A × F)
    (h : Matrix.blockDiagonal Q i j ≠ 0) : i.2 = j.2 := by
  by_contra hn
  exact h (by simp [Matrix.blockDiagonal, hn])

variable [Fintype A] [Fintype B] [Fintype F] [DecidableEq A] [DecidableEq B]

theorem jetLabel_apply (χ : Matrix B F ℂ) (Q : F → Matrix A A ℂ)
    (a : A) (b : B) (x : A) (f : F) :
    (((1 : Matrix A A ℂ) ⊗ₖ χ) * Matrix.blockDiagonal Q) (a,b) (x,f) =
      ((Q f ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ χ)) (a,b) (x,f) := by
  trans χ b f * Q f a x
  · rw [Matrix.mul_apply, Finset.sum_eq_single (a,f)]
    · simp [Matrix.kronecker_apply, Matrix.blockDiagonal]
    · rintro ⟨i,j⟩ _ h
      by_cases hi : a = i
      · have hj : j ≠ f := fun e => h (Prod.ext hi.symm e)
        simp [Matrix.blockDiagonal, hj]
      · simp [Matrix.kronecker_apply, Matrix.one_apply, hi]
    · simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single (x,b)]
    · simp [Matrix.kronecker_apply, mul_comm]
    · rintro ⟨i,j⟩ _ h
      by_cases hi : i = x
      · have hj : b ≠ j := fun e => h (Prod.ext hi e.symm)
        simp [Matrix.kronecker_apply, Matrix.one_apply, hj]
      · simp [Matrix.kronecker_apply, Matrix.one_apply, hi]
    · simp

end Q484.Smooth
