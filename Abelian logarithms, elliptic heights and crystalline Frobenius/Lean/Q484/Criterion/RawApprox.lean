import Q484.Criterion.TraceApprox

namespace Q484.Criterion

open NumberField Q484.Spectral

noncomputable section

variable {F J L : Type} [Field F] [NumberField F] [Fintype J]

def rawVector (ξ : F) (A : J → F) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => ∑ σ : F →ₐ[ℚ] ℂ, σ ξ * σ (A j))

private theorem evalRawSum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

/-- The original trace error, the individual sample errors and one final
rounding error suffice for the Frobenius input of buildTrace. -/
theorem rawApprox (s : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (A : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → J → F)
    (Y rounded : J → ℝ)
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ J)
    (err : Ideal (RingOfIntegers F) → L → ℝ)
    {a b tol : ℝ}
    (ha : ‖traceVector Y - rawVector ξ A‖ ≤ a)
    (he : ∀ v ∈ s, ∀ i ∈ samples v, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ s, ∑ i ∈ samples v, model v i) - traceVector rounded‖ ≤ b)
    (budget : a + (∑ v ∈ s, ∑ i ∈ samples v, err v i) + b ≤ tol) :
    frob (Y - rounded - fun j => (Algebra.trace ℚ F (rawTraceArray s samples ξ A lift T j) : ℝ)) ≤ tol := by
  classical
  have htrace : traceVector (fun j => (Algebra.trace ℚ F (rawTraceArray s samples ξ A lift T j) : ℝ)) =
      rawVector ξ A - ∑ v ∈ s, ∑ i ∈ samples v, rawVector (lift v i) (T v i) := by
    ext j : 1
    simpa [traceVector, rawVector, evalRawSum] using
      rawTraceArray_embeddings s samples ξ A lift T j
  have hs : ‖∑ v ∈ s, ∑ i ∈ samples v, (rawVector (lift v i) (T v i) - model v i)‖ ≤
      ∑ v ∈ s, ∑ i ∈ samples v, err v i := by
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
