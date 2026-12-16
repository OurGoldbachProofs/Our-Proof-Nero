import Q484.Compression.KronRank

namespace Q484.Compression
open Matrix
open scoped Kronecker

variable {H : ℕ} {I X Y : Type*} (e : I ≃ Fin H × X)

noncomputable def distinguishedLift (A : Matrix X X ℂ) : Matrix I I ℂ :=
  ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ A).submatrix e e

theorem distinguishedLift_rank_sub [Fintype I] [Fintype X] (A B : Matrix X X ℂ) :
    (distinguishedLift e A - distinguishedLift e B).rank ≤ H * (A - B).rank := by
  have h : distinguishedLift e A - distinguishedLift e B = distinguishedLift e (A - B) := by
    ext i j
    change (1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e j).1 * A (e i).2 (e j).2 -
      (1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e j).1 * B (e i).2 (e j).2 =
      (1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e j).1 * (A (e i).2 (e j).2 - B (e i).2 (e j).2)
    rw [mul_sub]
  rw [h]
  unfold distinguishedLift
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_kronecker_le _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (by
    simpa using (1 : Matrix (Fin H) (Fin H) ℂ).rank_le_card_width)

theorem distinguishedLift_diagonal [Fintype Y] [DecidableEq Y]
    (L : Matrix X Y ℂ) (R : Matrix Y X ℂ) (f : Y → ℂ) :
    ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ L).submatrix e id *
      Matrix.diagonal (fun x : Fin H × Y => f x.2) *
      ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ R).submatrix id e =
      distinguishedLift e (L * Matrix.diagonal f * R) := by
  let U : Matrix (Fin H) (Fin H) ℂ := 1
  have hd : Matrix.diagonal (fun x : Fin H × Y => f x.2) =
      U ⊗ₖ Matrix.diagonal f := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change Matrix.diagonal (fun x : Fin H × Y => f x.2) (a,b) (c,d) =
      U a c * Matrix.diagonal f b d
    by_cases ha : a = c <;> by_cases hb : b = d <;>
      simp [Matrix.diagonal_apply, U, Matrix.one_apply, ha, hb]
  rw [hd]
  have heq : (U ⊗ₖ L) * (U ⊗ₖ Matrix.diagonal f) * (U ⊗ₖ R) =
      U ⊗ₖ (L * Matrix.diagonal f * R) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [U]
  unfold distinguishedLift
  change ((U ⊗ₖ L).submatrix e id * (U ⊗ₖ Matrix.diagonal f) *
    (U ⊗ₖ R).submatrix id e) = (U ⊗ₖ (L * Matrix.diagonal f * R)).submatrix e e
  rw [← heq]
  rfl

end Q484.Compression
