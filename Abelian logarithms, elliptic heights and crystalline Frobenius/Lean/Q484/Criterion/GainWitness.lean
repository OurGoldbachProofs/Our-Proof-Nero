import Q484.Criterion.Gain

namespace Q484.Criterion

open NumberField
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

/-- The inclusion defining the ramification index already suffices,
including index zero for primes away from p. -/
theorem gainWitness_mem (p : ℕ) (v : Ideal (𝓞 F)) :
    (p : 𝓞 F) ∈ v ^ (Ideal.span {(p : ℤ)}).ramificationIdx' v := by
  have h : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) ≤
      v ^ (Ideal.span {(p : ℤ)}).ramificationIdx' v := Ideal.le_pow_ramificationIdx'
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem] at h
  exact h

/-- The exponent in prime_gain_cut gives a local denominator with
the norm bound required by clearAndSelect. P is the log radius. -/
theorem gainWitness (p : ℕ) [Fact p.Prime] (s : Finset (Ideal (𝓞 F)))
    (P : ℝ) (hP : 0 ≤ P)
    (K : ↥s → Type) [∀ v, NormedField (K v)] (τ : ∀ v, F →+* K v)
    (hmem : ∀ v : ↥s, (p : 𝓞 F) ∈ v.val ^ (Ideal.span {(p : ℤ)}).ramificationIdx' v.val)
    (hnorm : ∀ v, ‖τ v (p : F)‖ = (p : ℝ)⁻¹) :
    ∃ b : ↥s → 𝓞 F, (∀ v, b v ∈ v.val ^
        ((Ideal.span {(p : ℤ)}).ramificationIdx' v.val * ⌊P / Real.logb 2 p⌋₊)) ∧
      ∀ v, 1 ≤ ‖τ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ P := by
  let k := ⌊P / Real.logb 2 p⌋₊
  refine ⟨fun _ => (p : 𝓞 F) ^ k, ?_, ?_⟩
  · intro v
    rw [pow_mul]
    exact Ideal.pow_mem_pow (hmem v) k
  intro v
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hl : 0 < Real.logb 2 p :=
    div_pos (Real.log_pos hp) (Real.log_pos (by norm_num))
  have hk : (k : ℝ) * Real.logb 2 p ≤ P :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hP hl.le))
  have hpow : (p : ℝ) ^ k ≤ (2 : ℝ) ^ P := by
    calc
      _ = ((2 : ℝ) ^ Real.logb 2 p) ^ k := by
        rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp0]
      _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  rw [map_pow, map_natCast, map_pow, norm_pow, hnorm, inv_pow]
  exact (le_inv_mul_iff₀ (pow_pos hp0 k)).mpr (by simpa using hpow)

end Q484.Criterion
