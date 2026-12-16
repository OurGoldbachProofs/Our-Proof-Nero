import Mathlib

namespace Q484.Local
open scoped ENNReal

variable {K : Type*} [NontriviallyNormedField K] {r : ℝ≥0∞}

/-- The velocity of a scalar chart curve is its linear coefficient. -/
theorem seriesVelocity {f : K → K} {a : ℕ → K}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars K a) 0 r) :
    HasDerivAt f (a 1) 0 := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_one, smul_eq_mul,
    mul_one] using h.hasFPowerSeriesAt.hasDerivAt

/-- Componentwise series determine the chart velocity. -/
theorem seriesVelocityPi {ι : Type*} [Fintype ι] {f : K → ι → K} {a : ι → ℕ → K}
    (h : ∀ i, HasFPowerSeriesOnBall (fun z => f z i)
      (FormalMultilinearSeries.ofScalars K (a i)) 0 r) :
    HasDerivAt f (fun i => a i 1) 0 :=
  hasDerivAt_pi.mpr fun i => seriesVelocity (h i)

end Q484.Local
