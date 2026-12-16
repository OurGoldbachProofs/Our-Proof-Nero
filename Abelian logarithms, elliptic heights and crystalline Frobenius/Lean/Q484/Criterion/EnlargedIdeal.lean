import Q484.Readout.DyadicNorm

namespace Q484.Criterion
open scoped NumberField nonZeroDivisors
open Q484.Readout

variable {F : Type*} [Field F] [NumberField F]

/-- Lines 4738–4744. Take e v equal to the common cut times the
ramification index at v. -/
noncomputable def enlargedIdeal (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) : FractionalIdeal (𝓞 F)⁰ F :=
  FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 : F)^q) *
    (∏ v ∈ s, (v : FractionalIdeal (𝓞 F)⁰ F) ^ e v)⁻¹

theorem enlargedIdeal_absNorm (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) :
    FractionalIdeal.absNorm (enlargedIdeal q s e) =
      (2 : ℚ) ^ (q * Module.finrank ℚ F) / ∏ v ∈ s, (Ideal.absNorm v : ℚ) ^ e v := by
  rw [enlargedIdeal, map_mul, dyadic_absNorm, map_inv₀, map_prod, div_eq_mul_inv]
  simp only [map_pow, FractionalIdeal.coeIdeal_absNorm]

theorem enlargedIdeal_ne_zero (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) (hs : ∀ v ∈ s, v ≠ ⊥) :
    enlargedIdeal q s e ≠ 0 := by
  intro h
  have he := enlargedIdeal_absNorm q s e
  rw [h, map_zero] at he
  revert he
  apply Ne.symm
  exact div_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
    (Finset.prod_ne_zero_iff.mpr fun v hv => pow_ne_zero (e v)
      (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hs v hv))))

theorem enlargedIdeal_logb (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) (hs : ∀ v ∈ s, v ≠ ⊥) :
    Real.logb 2 (FractionalIdeal.absNorm (enlargedIdeal q s e) : ℝ) /
      (Module.finrank ℚ F : ℝ) =
    q - (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
      (Module.finrank ℚ F : ℝ) := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  have h2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hv : ∀ v ∈ s, (Ideal.absNorm v : ℝ) ^ e v ≠ 0 :=
    fun v h => pow_ne_zero _ (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hs v h)))
  rw [enlargedIdeal_absNorm]
  push_cast
  unfold Real.logb
  rw [Real.log_div (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
    (Finset.prod_ne_zero_iff.mpr hv), Real.log_prod hv, Real.log_pow,
    Nat.cast_mul, sub_div, sub_div, Finset.sum_div]
  simp only [Real.log_pow, mul_div_assoc]
  <;> field_simp

end Q484.Criterion

