import Mathlib

namespace Q484.Division

open NumberField

/-- Contract the two primes before testing divisibility in the integers. -/
theorem natCast_notMem_above {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] {N q : ℕ}
    (hn : 0 < N) (hq : q.Prime) (hnq : q ∉ N.primeFactors)
    (v : Ideal (𝓞 K)) (hvq : v.LiesOver (Ideal.span {(q : ℤ)}))
    (w : Ideal (𝓞 L)) (hwv : w.LiesOver v) : (N : 𝓞 L) ∉ w := by
  intro hw
  have hv : (N : 𝓞 K) ∈ v := by
    rw [hwv.1]
    change algebraMap (𝓞 K) (𝓞 L) (N : 𝓞 K) ∈ w
    rwa [map_natCast]
  have hz : (N : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [hvq.1]
    change algebraMap ℤ (𝓞 K) (N : ℤ) ∈ v
    rwa [map_natCast]
  have hd : (q : ℤ) ∣ (N : ℤ) := Ideal.mem_span_singleton.mp hz
  exact hnq (Nat.mem_primeFactors.mpr ⟨hq, by exact_mod_cast hd, hn.ne'⟩)

end Q484.Division
