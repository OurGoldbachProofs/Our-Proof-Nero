import Q484.Spectral.Trace
import Q484.Spectral.Dyadic
import Q484.Local.TraceIntegral

namespace Q484.Spectral

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- §13. Use the fraction description of each local ring to descend
the common power of two, then take the scalar trace. -/
theorem traceFromLocalRings (q : ℕ) (x : K)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ s : RingOfIntegers K, s ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K s * r = algebraMap (RingOfIntegers K) K y)
    (h : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) x) :
    ∃ n : ℤ, (Algebra.trace ℚ K x : ℝ) = 2 ^ q * (n : ℝ) := by
  apply Q484.Local.trace_of_local_membership
  intro M hm
  obtain ⟨r, hr, hx⟩ := h M hm
  obtain ⟨s, hs, y, hy⟩ := frac M hm r hr
  refine ⟨s, hs, y, ?_⟩
  rw [hx, mul_left_comm, hy]

/-- The Frobenius error controls the distinguished coordinate. -/
theorem traceRoundedNonzero {ι : Type*} [Fintype ι]
    (Y Z : ι → ℝ) (X : ι → K) (i : ι) (hi : Y i = 1)
    (q : ℕ) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ s : RingOfIntegers K, s ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K s * r = algebraMap (RingOfIntegers K) K y)
    (h : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) (X i))
    (err : ∑ j, (Y j - (Algebra.trace ℚ K (X j) : ℝ) - Z j)^2 < 1) :
    Z ≠ 0 := by
  refine rounded_ne_zero Y (fun j => (Algebra.trace ℚ K (X j) : ℝ)) Z i hi q hq
    (traceFromLocalRings q (X i) R frac h) ?_
  have bound := lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => (Y j - (Algebra.trace ℚ K (X j) : ℝ) - Z j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) err
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

end Q484.Spectral
