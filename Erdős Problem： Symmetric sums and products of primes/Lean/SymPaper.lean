import SymFull
import SymStationaryMean

/-!
# Symmetric sums and products of primes

The primary mathematical statements are `SymPrime.erdos_pomerance`,
`SymPrime.oscillation`, `SymPrime.alternation`, and `SymPrime.many_changes`.
The sequence is one-based, with `p k = Nat.nth Nat.Prime (k-1)`.
All compared indices are positive. The intermediate sample uses the index
interval [N,2N) and normalises displacements by log N.
-/
#print axioms SymPrime.empirical_mean
#print axioms SymPrime.stationary_mean
#print axioms SymPrime.finite_sieve
#print axioms SymPrime.rectangle_expectation
#print axioms SymPrime.positive_gaps
#print axioms SymPrime.component_ergodic
#print axioms SymPrime.avoid_components
#print axioms SymPrime.transfer
#print axioms Sym.Average.average_lemma
#print axioms Sym.Midpoint.factor
#print axioms SymPrime.divergent_signs
#print axioms SymPrime.example433
#print axioms SymPrime.oscillation
#print axioms SymPrime.alternation
#print axioms SymPrime.erdos_pomerance
#print axioms SymPrime.many_changes
#print axioms SymPrime.good_primes_infinite
#print axioms SymPrime.infinitely_many_no_changes

