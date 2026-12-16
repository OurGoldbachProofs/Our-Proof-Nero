import Q484.Mixed.CharacterLayer

namespace Q484.Mixed
open MvPolynomial

variable {F I T : Type} [Field F] [Fintype I] [Fintype T]

private theorem linear_power_arch (σ : F →+* ℂ) (u : I → ℤ)
    (h : ℕ) (d : I →₀ ℕ) :
    ‖σ (((∑ i, C (u i : F) * X i) ^ h).coeff d)‖ ≤ (∑ i, |(u i : ℝ)|) ^ h := by
  classical
  induction h generalizing d with
  | zero =>
    rw [pow_zero, coeff_one, pow_zero]
    split <;> simp
  | succ h ih =>
    rw [pow_succ', Finset.sum_mul, coeff_sum, map_sum, pow_succ', Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_assoc, coeff_C_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [coeff_X_mul']
    split
    · exact ih _
    · rw [map_zero, norm_zero]
      positivity

theorem characterLayer_arch [NumberField F] (σ : F →+* ℂ) {j N : ℕ}
    (hn : 0 < N) (hj : j ≤ N) (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1)
    (a : T → ℤ) (h : ℕ) (d : (I ⊕ T) →₀ ℕ) :
    ‖σ ((characterLayer I j N ζ a h).coeff d)‖ ≤ (∑ i, |(a i : ℝ)|) ^ h := by
  classical
  have unit (i : T) : ‖σ (ζ i : F)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow, ← map_pow, hζ, map_one, norm_one, one_pow]
  have hratio : ‖σ ((j : F) / (N : F))‖ ≤ 1 := by
    rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast,
      Complex.norm_natCast, div_le_one (by positivity)]
    exact_mod_cast hj
  have hfac : ‖σ ((h.factorial : F)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos h)
  rw [characterLayer, coeff_C_mul, map_mul, norm_mul]
  simp only [map_prod, map_zpow₀, norm_prod, norm_zpow, unit, one_zpow,
    Finset.prod_const_one, one_mul]
  rw [expLayer, mul_pow, ← map_pow, mul_comm _ (C ((h.factorial : F)⁻¹)), coeff_C_mul, coeff_C_mul,
    map_mul, norm_mul, map_mul, norm_mul, map_pow, norm_pow, mul_comm ‖σ ((h.factorial : F)⁻¹)‖]
  apply le_trans (mul_le_of_le_one_right (by positivity) hfac)
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) hratio))
  simpa [Fintype.sum_sum_type] using
    linear_power_arch σ (Sum.elim (fun _ : I => (0 : ℤ)) a) h d

end Q484.Mixed

