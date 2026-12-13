import GapsAppTwoCore
import GapsAppGrowth
import GapsAppBase
open Filter Topology
namespace GapsApp
theorem two_frequent (D : ℕ → ℕ) (a : ℕ → ℤ)
    (step : ∀ n, a (n+1) = a n + D n)
    (asymp : Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n)) atTop (𝓝 1))
    (dense : Dense (fun n => D n ≠ D (n+1))) :
    (∃ᶠ n in atTop, D n > D (n+1)) ∧ (∃ᶠ n in atTop, D n < D (n+1)) := by
  refine ⟨?_, frequent_rise D a step asymp⟩
  by_contra rare
  have hd := dense (1/2) (by norm_num)
  exact no_linear step asymp (show (0 : ℝ) < 1/4 by norm_num) (linear_of_rare_fall D (by simpa using hd) rare)
#print axioms two_frequent
end GapsApp
