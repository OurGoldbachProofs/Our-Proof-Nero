import Mathlib
open Finset
namespace SymPrime.Sieve
noncomputable def collision (C : ℝ) (d : ℕ) := ∏ p ∈ d.primeFactors, (1 + C / p)
end SymPrime.Sieve
