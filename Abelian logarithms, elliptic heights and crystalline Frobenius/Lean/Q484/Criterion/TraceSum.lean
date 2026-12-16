import Mathlib
import Q484.Criterion.LocalCongruence

namespace Q484.Criterion

open NumberField

/-- Lines 4759–4778. Separate the embedded original array from the sum
of the embedded samples, keeping the lift attached to the same embedding. -/
theorem rawTraceArray_embeddings {F J L : Type*} [Field F] [NumberField F]
    (s : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (A : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → J → F) (j : J) :
    (Algebra.trace ℚ F (rawTraceArray s samples ξ A lift T j) : ℂ) =
      (∑ σ : F →ₐ[ℚ] ℂ, σ ξ * σ (A j)) -
        ∑ v ∈ s, ∑ i ∈ samples v, ∑ σ : F →ₐ[ℚ] ℂ, σ (lift v i) * σ (T v i j) := by
  classical
  change algebraMap ℚ ℂ (Algebra.trace ℚ F (rawTraceArray s samples ξ A lift T j)) = _
  rw [trace_eq_sum_embeddings ℂ]
  simp only [rawTraceArray, map_sub, map_sum, map_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Q484.Criterion
