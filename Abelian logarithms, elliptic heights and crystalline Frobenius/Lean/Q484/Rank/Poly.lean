import Mathlib

namespace Q484.Rank

open MvPolynomial

variable {D κ ι ρ K : Type*} [Fintype ι] [Fintype ρ]

/-- The columns of the generic matrix in §11, in rational coordinates.
The variables for each input vector occupy a separate copy of the row index. -/
noncomputable def polyMatrix (A : D → Matrix ρ ρ ℚ) (d : κ → ι → D) :
    Matrix ρ κ (MvPolynomial (ι × ρ) ℚ) :=
  Matrix.of fun r j => ∑ i, ∑ s, C (A (d j i) r s) * X (i, s)

/-- Specialization simultaneously evaluates every column of the generic matrix. -/
theorem aeval_polyMatrix [Field K] [CharZero K]
    (A : D → Matrix ρ ρ ℚ) (d : κ → ι → D) (x : ι × ρ → K) :
    (polyMatrix A d).map (MvPolynomial.aeval x) =
      Matrix.of fun r j => ∑ i, ∑ s, algebraMap ℚ K (A (d j i) r s) * x (i, s) := by
  ext r j
  simp [polyMatrix, map_sum]

end Q484.Rank
