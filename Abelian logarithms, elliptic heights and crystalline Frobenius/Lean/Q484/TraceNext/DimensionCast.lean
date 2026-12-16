import Mathlib

namespace Q484.TraceNext
open Filter Asymptotics

theorem dimensionCast {U : ℕ → ℕ} {δ : ℕ → ℝ}
    (hδ : ∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => (U i:ℝ)^(-c))) :
    δ =o[atTop] (fun i => 1 / (U i:ℝ)^201) ∧
    δ =o[atTop] (fun i => ((U i:ℝ)^500)⁻¹) := by
  constructor
  · simpa only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]
      using hδ ((201 : ℕ) : ℝ) (by positivity)
  · simpa only [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
      using hδ ((500 : ℕ) : ℝ) (by positivity)

end Q484.TraceNext
