import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Gaps.Sieve

noncomputable def harmonicSum (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ) ^ s⌋₊, (n : ℝ)⁻¹

theorem harmonic_bounds {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N) :
    s * Real.log N ≤ harmonicSum N s ∧ harmonicSum N s ≤ 1 + s * Real.log N := by
  have base : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have bound := Real.one_le_rpow base hs
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, Real.log_rpow (zero_lt_one.trans_le base)] using
    And.intro (log_le_harmonic_floor _ (zero_le_one.trans bound))
      (harmonic_floor_le_one_add_log _ bound)

#print axioms harmonic_bounds
end Gaps.Sieve
