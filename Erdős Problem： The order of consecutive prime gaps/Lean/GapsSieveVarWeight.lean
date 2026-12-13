import GapsSieveHarmBase

namespace Gaps.Sieve
noncomputable def weightedMass (W N : ℕ) (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ d ∈ support W ⌊(N : ℝ)^s⌋₊, (d.totient : ℝ)⁻¹ * f (Real.log d / Real.log N)
end Gaps.Sieve
