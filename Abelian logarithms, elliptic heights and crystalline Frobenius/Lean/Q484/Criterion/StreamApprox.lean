import Q484.Tensor.EntryRelabel

namespace Q484.Criterion

open NumberField Q484.Tensor Q484.Spectral

theorem frob_relabel {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (x : J → ℝ) :
    frob (x ∘ e) = frob x := by
  unfold frob
  exact congrArg Real.sqrt (Equiv.sum_comp e (fun j => (x j)^2))

theorem euclidean_relabel_norm {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (x : EuclideanSpace ℂ J) :
    ‖(WithLp.toLp 2 (fun i => x (e i)) : EuclideanSpace ℂ I)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Equiv.sum_comp e (fun j => ‖x j‖ ^ 2))

variable {K : Type*} [Field K] {fp : K} {F : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F} {s d t : ℕ}

/-- Estimate in the original station coordinates and transport the single
resulting norm bound to the chain coordinates used by buildTrace. -/
theorem streamTraceApprox (B : LocalData fp F (StationStreams s d t) q R)
    (Y rounded : ChainEntries s d t → ℝ)
    (model : Ideal (RingOfIntegers F) → B.L → EuclideanSpace ℂ (StationStreams s d t))
    (err : Ideal (RingOfIntegers F) → B.L → ℝ)
    {a b tol : ℝ}
    (ha : ‖traceVector (Y ∘ streamEntries s d t) - B.originalVector‖ ≤ a)
    (he : ∀ v ∈ B.s, ∀ i ∈ B.samples v, ‖B.sampleVector v i - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ B.s, ∑ i ∈ B.samples v, model v i) -
      traceVector (rounded ∘ streamEntries s d t)‖ ≤ b)
    (budget : a + (∑ v ∈ B.s, ∑ i ∈ B.samples v, err v i) + b ≤ tol) :
    frob (Y - rounded - fun j => (Algebra.trace ℚ F ((streamLocalData B).X j) : ℝ)) ≤ tol := by
  rw [← frob_relabel (streamEntries s d t)]
  have h : (Y - rounded - fun j => (Algebra.trace ℚ F ((streamLocalData B).X j) : ℝ)) ∘
      streamEntries s d t = (Y ∘ streamEntries s d t) - (rounded ∘ streamEntries s d t) -
        fun j => (Algebra.trace ℚ F (B.X j) : ℝ) := by
    funext j
    simp [streamLocalData]
  rw [h]
  exact B.traceApprox _ _ model err ha he hb budget

end Q484.Criterion
