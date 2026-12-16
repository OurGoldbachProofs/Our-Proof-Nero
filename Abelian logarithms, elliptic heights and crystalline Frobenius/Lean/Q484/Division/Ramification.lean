import Q484.Division.Bounds

namespace Q484.Division

open NumberField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- At all finite places above rational primes outside T the relative index is one. -/
def unramifiedOutside (T : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∉ T →
    ∀ v : Ideal (𝓞 K), v.IsMaximal → v.LiesOver (Ideal.span {(q : ℤ)}) →
      ∀ w : Ideal (𝓞 L), w.IsMaximal → w.LiesOver v → v.ramificationIdx' w = 1

/-- Explicit external input from the argument of Fan–Wan, 2612.01654v1,
Lemma 5.1, p. 24. The proof uses the Eisenstein derivative estimate
d ≤ e - 1 + e ord_v(e), divisibility of the ramification index by the
Galois degree, norms and the discriminant tower formula. This isolates
the general inequality used there, before specializing to division fields. -/
def fwDifferentBound (T : Finset ℕ) : Prop :=
  IsGalois K L → (∀ q ∈ T, Nat.Prime q) → unramifiedOutside K L T →
    rootDiscr L ≤ rootDiscr K * ↑(Module.finrank K L) * ↑(∏ q ∈ T, q)

theorem division_bound_of_unramified [IsScalarTower ℚ K L]
    (S : Finset ℕ) (N b : ℕ) (hN : 0 < N)
    (hd : Module.finrank K L ≤ N ^ b) (hgal : IsGalois K L)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (hu : unramifiedOutside K L (S ∪ N.primeFactors))
    (hFW : fwDifferentBound K L (S ∪ N.primeFactors)) :
    (Module.finrank ℚ L : ℝ) + rootDiscr L ≤
      divisionBoundConstant K S * (N : ℝ) ^ (b + 1) := by
  apply division_polynomial_bound K L S N b hN hd
  refine hFW hgal ?_ hu
  intro q hq
  rcases Finset.mem_union.mp hq with hs | hn
  · exact hS q hs
  · exact Nat.prime_of_mem_primeFactors hn

end Q484.Division
