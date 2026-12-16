import Mathlib

namespace Q484.Local

/-- The exact factorial cost on a normalized extension of the p-adics.
The normed algebra structure encodes the normalization, with no
restriction on ramification or residue degree. -/
theorem local_inverse_factorial_norm (p : ℕ) [Fact p.Prime]
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖(n.factorial : K)⁻¹‖ = (p : ℝ) ^ multiplicity p n.factorial := by
  have hn : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] K) n.factorial,
      norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hn, Padic.valuation_natCast,
      zpow_neg, inv_inv, zpow_natCast]

/-- Uniform bound for the factorial denominator in the local Taylor expansion. -/
theorem local_inverse_factorial_le (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖(n.factorial : K)⁻¹‖ ≤ (p : ℝ) ^ n := by
  rw [local_inverse_factorial_norm p K n]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le)
    (multiplicity_factorial_le (p := p) n)

end Q484.Local
