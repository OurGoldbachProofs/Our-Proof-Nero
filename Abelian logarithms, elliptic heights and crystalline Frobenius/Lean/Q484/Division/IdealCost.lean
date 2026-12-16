import Mathlib

namespace Q484.Division
open NumberField IsDedekindDomain
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The simultaneous integral local conditions for a product of distinct prime powers. -/
theorem mem_prod_prime_powers (s : Finset (HeightOneSpectrum (𝓞 F)))
    (n : HeightOneSpectrum (𝓞 F) → ℕ) (a : 𝓞 F)
    (h : ∀ q ∈ s, a ∈ q.asIdeal ^ n q) :
    a ∈ ∏ q ∈ s, q.asIdeal ^ n q := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simpa only [Ideal.mem_iInf] using h
  · intro v _ w _ hvw
    exact (v.isCoprime_of_ne w hvw).pow

/-- The integral ideal contributes exactly its log norm in local prime-power costs. -/
theorem ideal_cost_exists (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 F)), ∃ n : HeightOneSpectrum (𝓞 F) → ℕ,
      J = ∏ q ∈ s, q.asIdeal ^ n q ∧
      ∑ q ∈ s, (n q : ℝ) * Real.log (Ideal.absNorm q.asIdeal : ℝ) =
        Real.log (Ideal.absNorm J : ℝ) := by
  classical
  let s := (Ideal.hasFiniteMulSupport (I := J) hJ).toFinset
  let n := fun q : HeightOneSpectrum (𝓞 F) =>
    (Associates.mk q.asIdeal).count (Associates.mk J).factors
  have he : J = ∏ q ∈ s, q.asIdeal ^ n q := by
    have hf := Ideal.finprod_heightOneSpectrum_factorization (I := J) hJ
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport (I := J) hJ)] at hf
    exact hf.symm
  refine ⟨s, n, he, ?_⟩
  conv_rhs => rw [he, map_prod, Nat.cast_prod]
  simp_rw [map_pow, Nat.cast_pow]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro q _
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot))

end
end Q484.Division
