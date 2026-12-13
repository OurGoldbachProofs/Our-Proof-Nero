import SymStationaryNth
import SymSieveCheb
open Finset Filter
namespace SymPrime

theorem sample_moment (j : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ k ∈ Ico N (2*N), |((Nat.nth Nat.Prime (((k:ℤ)+j).toNat - 1) : ℝ) -
       Nat.nth Nat.Prime (k-1))/Real.log N|) ≤ (N:ℝ)*C :=
  nth_moment SymSieve.nth_prime_bound j

#print axioms sample_moment
end SymPrime
