import Mathlib

namespace Q484.AddChange
open NumberField Filter

variable {K : Type*} [Field K] [NumberField K]

private theorem nat_bound (v : FinitePlace K) (m : ℕ) : v (m : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)
  rw [map_natCast, FinitePlace.norm_embedding_eq] at h
  exact h

/-- A single positive rational integer absorbs all the finite-place constants. -/
theorem base_constants (B : FinitePlace K → ℝ) (hB : ∀ v, 1 ≤ B v)
    (hfin : ∀ᶠ v in cofinite, B v = 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ v : FinitePlace K, B v ≤ (v (M : K))⁻¹ := by
  classical
  have local_bound (v : FinitePlace K) :
      ∃ m : ℕ, 0 < m ∧ v (m : K) ≤ (B v)⁻¹ := by
    let n := Ideal.absNorm v.maximalIdeal.asIdeal
    have hn : 0 < n := Nat.pos_of_ne_zero
      (fun he => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp he))
    have hv : v (n : K) < 1 := by
      have h := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal (n : 𝓞 K)).mpr
        (Ideal.absNorm_mem v.maximalIdeal.asIdeal)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (zero_lt_one.trans_le (hB v))) hv
    refine ⟨n ^ k, pow_pos hn k, ?_⟩
    rw [Nat.cast_pow, map_pow]
    exact hk.le
  choose m hm hmv using local_bound
  have hf : {v | B v ≠ 1}.Finite := hfin
  let S := hf.toFinset
  let M := ∏ v ∈ S, m v
  have hM : 0 < M := Finset.prod_pos (fun v _ => hm v)
  refine ⟨M, hM, ?_⟩
  intro v
  have hp : 0 < v (M : K) := v.val.pos (Nat.cast_ne_zero.mpr hM.ne')
  rw [← inv_inv (B v), inv_le_inv₀ (inv_pos.mpr (zero_lt_one.trans_le (hB v))) hp]
  by_cases hv : B v = 1
  · rw [hv, inv_one]
    exact nat_bound v M
  have hs : v ∈ S := hf.mem_toFinset.mpr hv
  obtain ⟨a, ha⟩ : m v ∣ M := Finset.dvd_prod_of_mem m hs
  rw [ha, Nat.cast_mul, map_mul]
  exact (mul_le_of_le_one_right (apply_nonneg v _) (nat_bound v a)).trans (hmv v)

end Q484.AddChange
