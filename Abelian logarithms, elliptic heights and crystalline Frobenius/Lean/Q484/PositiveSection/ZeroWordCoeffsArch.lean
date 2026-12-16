import Q484.PositiveSection.ZeroWordCoeffs

namespace Q484.PositiveSection
open MvPolynomial

theorem zeroWordCoeffsArch {I F U : Type} [Field F]
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ) (B r₀ : ℝ)
    (harch : ∀ u (τ : F →+* ℂ) j, ‖τ ((q u).coeff j)‖ ≤ B * Real.exp r₀ + 2 / (2 : ℝ)^bits u)
    (ψ : F →+* ℂ) (u : U) (m : I →₀ ℕ) :
    ‖ψ ((q u).coeff m)‖ ≤ Real.exp
      (Real.log ((2^bitsMax : ℕ):ℝ) + Real.log (max 1 (B * Real.exp r₀ + 2))) := by
  have h : 1 ≤ ((2^bitsMax : ℕ):ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le h),
    Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  refine (harch u ψ m).trans (le_trans ?_ (le_mul_of_one_le_left
    (zero_le_one.trans (le_max_left _ _)) h))
  refine le_trans ?_ (le_max_right _ _)
  exact add_le_add le_rfl (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

end Q484.PositiveSection
