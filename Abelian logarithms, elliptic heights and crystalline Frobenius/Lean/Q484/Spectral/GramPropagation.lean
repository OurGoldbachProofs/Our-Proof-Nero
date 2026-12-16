import Q484.Spectral.LegPerm

namespace Q484.Spectral
open scoped Matrix

variable {α ι κ : Type*} {d : α → Type*} [Fintype α] [DecidableEq α]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype ι]

/-- Appendix B. The double sum is the finite expectation with its
denominators cleared. No nonempty assumption on the input is required. -/
theorem legGramMatrixSum (V : Matrix ι (∀ i, d i) ℂ) :
    (Fintype.card (∀ i, d i) : ℂ) •
      (∑ π : ∀ i, Equiv.Perm (d i), ∑ σ : ∀ i, d i → Bool,
        (legSignedColumns (V.submatrix id (legPerm π)) σ)ᴴ *
          legSignedColumns (V.submatrix id (legPerm π)) σ) =
    ((Fintype.card (∀ i, d i → Bool) : ℂ) *
      (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ) * (Vᴴ * V).trace) •
      (1 : Matrix (∀ i, d i) (∀ i, d i) ℂ) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.one_apply]
  have h := legRandomizedGramSum V x y
  unfold legSignedGramSum at h
  rw [mul_comm, h]
  split <;> simp

/-- Passing the randomized node through any fixed incoming matrix.
In a conditional expectation W can depend on all previous nodes. -/
theorem legGramPropagation (V : Matrix ι (∀ i, d i) ℂ)
    (W : Matrix (∀ i, d i) κ ℂ) :
    (Fintype.card (∀ i, d i) : ℂ) •
      (∑ π : ∀ i, Equiv.Perm (d i), ∑ σ : ∀ i, d i → Bool,
        (legSignedColumns (V.submatrix id (legPerm π)) σ * W)ᴴ *
          (legSignedColumns (V.submatrix id (legPerm π)) σ * W)) =
    ((Fintype.card (∀ i, d i → Bool) : ℂ) *
      (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ) * (Vᴴ * V).trace) •
      (Wᴴ * W) := by
  have h := congrArg (fun G => Wᴴ * G * W) (legGramMatrixSum V)
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

end Q484.Spectral
