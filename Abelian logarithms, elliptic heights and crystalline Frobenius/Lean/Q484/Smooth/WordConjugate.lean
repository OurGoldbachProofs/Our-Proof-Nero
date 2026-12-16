import Mathlib

namespace Q484.Smooth

variable {S I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : S → Matrix I I ℂ) (U : Matrix J I ℂ) (V : Matrix I J ℂ)
    (hu : U * V = 1) (hv : V * U = 1)

include hu hv

theorem wordConjugate (w : List S) :
    (w.map fun a => U * A a * V).prod = U * (w.map A).prod * V := by
  induction w with
  | nil => simp [hu]
  | cons a w ih =>
    have cancel (X : Matrix I J ℂ) : V * (U * X) = X := by
      rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [Matrix.mul_assoc, cancel]

theorem wordConjugate_rank (w : List S) (B : Matrix I I ℂ) {N r : ℕ}
    (h : ((w.map A).prod - B).rank * N ≤ r) :
    (U * B * V - (w.map fun a => U * A a * V).prod).rank * N ≤ r := by
  rw [wordConjugate A U V hu hv w]
  have he : U * B * V - U * (w.map A).prod * V =
      (-U) * ((w.map A).prod - B) * V := by
    rw [Matrix.neg_mul, Matrix.mul_sub, neg_sub, Matrix.sub_mul]
  rw [he]
  exact (Nat.mul_le_mul_right N ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _))).trans h

end Q484.Smooth
