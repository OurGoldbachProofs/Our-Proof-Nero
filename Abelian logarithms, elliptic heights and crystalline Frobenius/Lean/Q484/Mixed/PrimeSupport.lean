import Q484.Division.Exceptions

namespace Q484.Mixed
open NumberField

/-- Outside the prime divisors of the absolute norms of the numerator
and denominator ideals all of the marked torus coordinates are units. -/
theorem primeSupport {K T : Type} [Field K] [NumberField K] [Fintype T]
    (a : T → Kˣ) :
    ∃ (b c : T → 𝓞 K) (S : Finset ℕ),
      (∀ i, b i ≠ 0 ∧ c i ≠ 0 ∧ (a i : K) = (b i : K) / (c i : K)) ∧
      (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v := by
  classical
  have frac (i : T) : ∃ b c : 𝓞 K, b ≠ 0 ∧ c ≠ 0 ∧
      (a i : K) = (b : K) / (c : K) := by
    obtain ⟨b, c, _, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a i : K)
    refine ⟨b, c, ?_, ?_, h.symm⟩
    · intro hb
      rw [hb, map_zero, zero_div] at h
      exact (a i).ne_zero h.symm
    · intro hc
      rw [hc, map_zero, div_zero] at h
      exact (a i).ne_zero h.symm
  choose b c h using frac
  choose S hS hv using fun i =>
    Q484.Division.finite_prime_exceptions (b i * c i) (mul_ne_zero (h i).1 (h i).2.1)
  refine ⟨b, c, Finset.univ.biUnion S, h, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
    exact hS i q hi
  · intro q hq hqS v hm hl i
    have hi : q ∉ S i := fun hi => hqS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hn := hv i q hq hi v hm hl
    exact ⟨fun hb => hn (v.mul_mem_right _ hb), fun hc => hn (v.mul_mem_left _ hc)⟩

end Q484.Mixed
