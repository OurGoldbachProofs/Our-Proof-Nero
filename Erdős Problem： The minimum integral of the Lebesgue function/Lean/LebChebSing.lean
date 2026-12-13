import LebChebSingCombine
import LebChebSingExchange
import LebChebSingEuler
import LebChebSingFourier
import LebChebSingTail
open Real MeasureTheory Filter
open scoped Real
namespace Leb
theorem constant_summable : Summable (fun k : ℕ => (Real.eulerMascheroniConstant + Real.log (2 * (k + 1 : ℝ))) / (4 * (k + 1 : ℝ)^2 - 1)) :=
  (singular_combine 1 le_rfl coeff_sum (cosine_tail euler_integral_limit)
    (singular_exchange 1 le_rfl sin_abs_series)).1
theorem singular_integral : ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 1 ≤ T →
    |(∫ u in 0..T, |Real.sin u| / u) - (2/π * Real.log T + π * constant / 4)| ≤ B/T :=
  ⟨6/π, by positivity, fun T ht =>
    (singular_combine T ht coeff_sum (cosine_tail euler_integral_limit)
      (singular_exchange T ht sin_abs_series)).2⟩
#print axioms constant_summable
#print axioms singular_integral
end Leb
