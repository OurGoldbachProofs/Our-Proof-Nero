import GapsSieveHarmLogCore
import GapsSieveHarmSmooth
namespace Gaps.Sieve
theorem smooth_log_le {D : ℕ} (hD : D ≠ 0) (s : Finset ℕ) :
    (∑ n ∈ s, if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then Real.log n / n else 0) ≤
      ((D : ℝ) / D.totient) * ∑ p ∈ D.primeFactors, Real.log p / (p - 1 : ℝ) :=
  smooth_log_bound s (smooth_hasSum hD)
#print axioms smooth_log_le
end Gaps.Sieve
