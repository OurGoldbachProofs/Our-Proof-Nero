import Q484.Criterion.TraceSum
import Q484.Criterion.LocalData
import Q484.Spectral.ATG

namespace Q484.Criterion

open NumberField Q484.Spectral

noncomputable section

variable {K : Type*} [Field K] {fp : K} {F J : Type} [Field F] [NumberField F]
    [Fintype J] {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}

def traceVector (Y : J → ℝ) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => (Y j : ℂ))

theorem traceVector_norm (Y : J → ℝ) : ‖traceVector Y‖ = frob Y := by
  rw [EuclideanSpace.norm_eq]
  simp [traceVector, frob, Complex.norm_real, Real.norm_eq_abs, sq_abs]

def LocalData.originalVector (B : LocalData fp F J q R) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => ∑ σ : F →ₐ[ℚ] ℂ, σ B.ξ * σ (B.A j))

def LocalData.sampleVector (B : LocalData fp F J q R)
    (v : Ideal (RingOfIntegers F)) (i : B.L) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => ∑ σ : F →ₐ[ℚ] ℂ, σ (B.lift v i) * σ (B.T v i j))

private theorem evalTraceSum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

/-- The original trace error, the individual sample errors and one final
rounding error suffice for the Frobenius input of buildTrace. -/
theorem LocalData.traceApprox (B : LocalData fp F J q R)
    (Y rounded : J → ℝ)
    (model : Ideal (RingOfIntegers F) → B.L → EuclideanSpace ℂ J)
    (err : Ideal (RingOfIntegers F) → B.L → ℝ)
    {a b tol : ℝ}
    (ha : ‖traceVector Y - B.originalVector‖ ≤ a)
    (he : ∀ v ∈ B.s, ∀ i ∈ B.samples v, ‖B.sampleVector v i - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ B.s, ∑ i ∈ B.samples v, model v i) - traceVector rounded‖ ≤ b)
    (budget : a + (∑ v ∈ B.s, ∑ i ∈ B.samples v, err v i) + b ≤ tol) :
    frob (Y - rounded - fun j => (Algebra.trace ℚ F (B.X j) : ℝ)) ≤ tol := by
  classical
  have htrace : traceVector (fun j => (Algebra.trace ℚ F (B.X j) : ℝ)) =
      B.originalVector - ∑ v ∈ B.s, ∑ i ∈ B.samples v, B.sampleVector v i := by
    ext j : 1
    simpa [traceVector, originalVector, sampleVector, evalTraceSum, LocalData.X] using
      rawTraceArray_embeddings B.s B.samples B.ξ B.A B.lift B.T j
  have hs : ‖∑ v ∈ B.s, ∑ i ∈ B.samples v, (B.sampleVector v i - model v i)‖ ≤
      ∑ v ∈ B.s, ∑ i ∈ B.samples v, err v i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (he v hv))
  have split (x y z : J → ℝ) :
      traceVector (x - y - z) = traceVector x - traceVector y - traceVector z := by
    ext j : 1
    simp [traceVector]
  rw [← traceVector_norm, split, htrace]
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ha hs)) hb)
  simp only [Finset.sum_sub_distrib] at h
  convert h.trans budget using 2
  abel

end
end Q484.Criterion
