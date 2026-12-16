import Mathlib

namespace Q484.Readout

open Filter MvPolynomial

variable {ι : Type*} [Fintype ι]

private theorem eventual_scalar_le_nat (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Nat.cast_le.mpr hm)

theorem nodeEval_polynomial_bound (f : MvPolynomial ι ℚ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f‖ ≤ (m : ℝ)^d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [eventual_scalar_le_nat ‖algebraMap ℚ ℂ c‖] with m hm
    intro z _
    rw [aeval_C, pow_one]
    exact hm
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, eventual_scalar_le_nat 2] with m h₁ h₂ hm
    intro z hz
    have h : (1 : ℝ) ≤ m := by linarith
    rw [map_add, pow_succ]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (m : ℝ)^(max i j) + (m : ℝ)^(max i j) :=
        add_le_add ((h₁ z hz).trans (pow_le_pow_right₀ h (le_max_left i j)))
          ((h₂ z hz).trans (pow_le_pow_right₀ h (le_max_right i j)))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  | mul_X f i hf =>
    obtain ⟨d, hd⟩ := hf
    refine ⟨d + D, ?_⟩
    filter_upwards [hd] with m hm
    intro z hz
    rw [map_mul, aeval_X, norm_mul, pow_add]
    exact mul_le_mul (hm z hz) ((norm_le_pi_norm z i).trans hz)
      (norm_nonneg _) (by positivity)

theorem nodeEval_bound (f : MvPolynomial ι ℚ) (a : ι → ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖aeval z f / aeval a f‖ ≤ (m : ℝ)^d := by
  obtain ⟨d, hd⟩ := nodeEval_polynomial_bound f D
  refine ⟨d + 1, ?_⟩
  filter_upwards [hd, eventual_scalar_le_nat ‖(aeval a f)⁻¹‖] with m hm ha
  intro z hz
  rw [div_eq_mul_inv, norm_mul, pow_succ]
  exact mul_le_mul (hm z hz) ha (norm_nonneg _) (by positivity)

end Q484.Readout
