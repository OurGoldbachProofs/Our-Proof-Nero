import Mathlib

namespace Q484.Division

open NumberField

/-- The prime divisors of the absolute norm of (a) contain all rational
primes below a prime at which the chosen denominator vanishes. -/
theorem finite_prime_exceptions {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (ha : a ≠ 0) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) → a ∉ v := by
  let I : Ideal (𝓞 K) := Ideal.span {a}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hn : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
  refine ⟨(Ideal.absNorm I).primeFactors, fun _ h => Nat.prime_of_mem_primeFactors h, ?_⟩
  intro q hq hex v _ hvq hav
  have hi : I ≤ v := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hav)
  have hv : (Ideal.absNorm I : 𝓞 K) ∈ v := hi (Ideal.absNorm_mem I)
  have hz : (Ideal.absNorm I : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [hvq.1]
    change algebraMap ℤ (𝓞 K) (Ideal.absNorm I : ℤ) ∈ v
    rwa [map_natCast]
  have hd : (q : ℤ) ∣ (Ideal.absNorm I : ℤ) := Ideal.mem_span_singleton.mp hz
  exact hex (Nat.mem_primeFactors.mpr ⟨hq, by exact_mod_cast hd, hn⟩)

end Q484.Division
