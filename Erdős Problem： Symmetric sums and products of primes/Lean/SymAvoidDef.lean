import SymBase
open MeasureTheory
open scoped ENNReal
namespace SymPrime
def Sieve (μ : Measure Ω) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : Fin r → ℝ, ∀ t : ℝ, 0 < t →
    μ {ω | ∃ n : Fin r → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧
      ∀ i, |ω (n i) - x i| < t} ≤ C * (ENNReal.ofReal t)^r
end SymPrime
