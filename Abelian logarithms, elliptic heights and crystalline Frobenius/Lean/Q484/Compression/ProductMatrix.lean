import Mathlib

namespace Q484.Compression

variable {J : Type*} [Fintype J] {X Y Z : J → Type*}

/-- Tensor product in the basis of tuples of factor indices. -/
noncomputable def piMatrix (M : ∀ j, Matrix (Y j) (X j) ℂ) :
    Matrix (∀ j, Y j) (∀ j, X j) ℂ :=
  Matrix.of fun y x => ∏ j, M j (y j) (x j)

theorem piMatrix_apply (M : ∀ j, Matrix (Y j) (X j) ℂ)
    (y : ∀ j, Y j) (x : ∀ j, X j) :
    piMatrix M y x = ∏ j, M j (y j) (x j) := rfl

theorem piMatrix_mul [DecidableEq J] [∀ j, Fintype (Y j)]
    (M : ∀ j, Matrix (Z j) (Y j) ℂ) (N : ∀ j, Matrix (Y j) (X j) ℂ) :
    piMatrix M * piMatrix N = piMatrix (fun j => M j * N j) := by
  ext z x
  simp only [Matrix.mul_apply, piMatrix_apply]
  rw [Fintype.prod_sum (fun j (y : Y j) => M j (z j) y * N j y (x j))]
  simp only [Finset.prod_mul_distrib]

theorem piMatrix_diagonal [∀ j, DecidableEq (X j)] (d : ∀ j, X j → ℂ) :
    piMatrix (fun j => Matrix.diagonal (d j)) =
      Matrix.diagonal (fun x : ∀ j, X j => ∏ j, d j (x j)) := by
  ext y x
  by_cases h : y = x
  · subst y
    simp [piMatrix_apply]
  · rw [piMatrix_apply, Matrix.diagonal_apply, if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Matrix.diagonal_apply, if_neg hj]

theorem piMatrix_one (X : J → Type*) [∀ j, DecidableEq (X j)] :
    piMatrix (fun j => (1 : Matrix (X j) (X j) ℂ)) = 1 := by
  ext y x
  by_cases h : y = x
  · subst y
    simp [piMatrix_apply]
  · rw [piMatrix_apply, Matrix.one_apply, if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Matrix.one_apply, if_neg hj]

end Q484.Compression
