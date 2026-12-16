import Q484.Spectral.Trace

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {F K J L : Type*} [Field F] [NumberField F] [Field K]

/-- The array inside the trace in lines 4759–4770. -/
def rawTraceArray (s : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (A : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → J → F) (j : J) : F :=
  ξ * A j - ∑ v ∈ s, ∑ i ∈ samples v, lift v i * T v i j

/-- Entrywise construction of TraceData.congruent. The residual estimate
at selected places is used only when the proposed relation vanishes.
The other inputs are the scalar lift congruences, integrality of the
main array away from s, and the denominator property of each sample. -/
theorem rawTraceArray_congruent (fp : K) (q : ℕ)
    (s : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (A : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → J → F)
    (c : Ideal (RingOfIntegers F) → L → F)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ M : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R M) F)
    (hden : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, ∀ i ∈ samples v,
      ∀ d ∈ D M v i, ∀ j, d * T v i j ∈ R M)
    (hzero : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, v ≠ M → ∀ i ∈ samples v,
      localMultiple (2 ^ q) (D M v i : Set F) (lift v i))
    (hcong : ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ i ∈ samples M,
      localMultiple (2 ^ q) (D M M i : Set F) (ξ * c M i - lift M i))
    (hres : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i ∈ samples M, c M i * T M i j)))
    (hξ : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (hA : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M)
    (j : J) : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (rawTraceArray s samples ξ A lift T j) := by
  classical
  intro hf M hM
  unfold rawTraceArray
  by_cases hs : M ∈ s
  · exact selected_trace_mem s M hs samples (D M) lift (fun v i => T v i j)
      ξ (A j) (c M) (hres hf M hs hM j) (hcong M hs hM) (hzero M hM)
      (fun v hv i hi d hd => hden M hM v hv i hi d hd j)
  · obtain ⟨b, hb, he⟩ := hξ M hM hs
    have hm : localMultiple (2 ^ q) (R M : Set F) (ξ * A j) :=
      ⟨b * A j, (R M).mul_mem hb (hA M hM hs j), by rw [he, mul_assoc]⟩
    exact unselected_trace_mem s samples (D M) lift (fun v i => T v i j) hm
      (fun v hv => hzero M hM v hv (fun e => hs (e ▸ hv)))
      (fun v hv i hi d hd => hden M hM v hv i hi d hd j)

end Q484.Criterion

