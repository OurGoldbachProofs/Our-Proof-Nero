import Mathlib

namespace Q484.Smooth

variable {E I : Type*} [DecidableEq I]

noncomputable def coordIn (e : E ↪ I) : Matrix I E ℂ :=
  Matrix.of fun i a => if i = e a then 1 else 0

noncomputable def coordOut (e : E ↪ I) : Matrix E I ℂ :=
  Matrix.of fun a i => if i = e a then 1 else 0

theorem coord_left [Fintype I] [DecidableEq E] (e : E ↪ I) :
    coordOut e * coordIn e = 1 := by
  ext a b : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (e a)]
  · simp [coordOut, coordIn, Matrix.one_apply]
  · intro i _ hi
    simp [coordOut, hi]
  · simp

theorem coord_diag [Fintype I] [Fintype E] [DecidableEq E] (e : E ↪ I) (f : I → ℂ) :
    Matrix.diagonal f * coordIn e = coordIn e * Matrix.diagonal (fun a => f (e a)) := by
  ext i a : 1
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = e a
  · subst i
    simp [coordIn]
  · simp [coordIn, h]

end Q484.Smooth
