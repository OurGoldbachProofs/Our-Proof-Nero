import Q484.Spectral.GramPropagation

namespace Q484.Spectral
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Frobenius norm, summed by columns. -/
noncomputable def frobeniusSq (A : Matrix ι κ ℂ) : ℝ :=
  ∑ j, ∑ i, ‖A i j‖ ^ 2

theorem traceGramFrobenius (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = (frobeniusSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobeniusSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change (starRingEnd ℂ) (A i j) * A i j = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {α : Type*} {d : α → Type*} [Fintype α] [DecidableEq α]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Appendix B. Exact finite average, after clearing the cardinalities. -/
theorem legGramNorm (V : Matrix ι (∀ i, d i) ℂ) (W : Matrix (∀ i, d i) κ ℂ) :
    (Fintype.card (∀ i, d i) : ℝ) *
      (∑ π : ∀ i, Equiv.Perm (d i), ∑ σ : ∀ i, d i → Bool,
        frobeniusSq (legSignedColumns (V.submatrix id (legPerm π)) σ * W)) =
    (Fintype.card (∀ i, d i → Bool) : ℝ) *
      (Fintype.card (∀ i, Equiv.Perm (d i)) : ℝ) * frobeniusSq V * frobeniusSq W := by
  have h := congrArg Matrix.trace (legGramPropagation V W)
  apply Complex.ofReal_injective
  simpa only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, traceGramFrobenius,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum] using h

end Q484.Spectral
