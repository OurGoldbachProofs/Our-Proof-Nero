import Mathlib

namespace Q484.Height
open Filter MvPolynomial

/-- Uniform in the point, for arbitrary variable sets and a fixed scalar divisor. -/
theorem polyGrowth {ι : Type*} (p : MvPolynomial ι ℚ) (c : ℂ) (b : ℕ) :
    ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ m : ι → ℂ, (∀ i, ‖m i‖ ≤ (k : ℝ)^b) →
      ‖aeval m p / c‖ ≤ (k : ℝ)^d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, hn⟩ := exists_nat_gt ‖algebraMap ℚ ℂ a / c‖
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop n] with k hk
    intro m _
    rw [aeval_C, pow_one]
    exact hn.le.trans (Nat.cast_le.mpr hk)
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, eventually_ge_atTop 2] with k h₁ h₂ hk
    intro m hm
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h' : (1 : ℝ) ≤ k := by linarith
    rw [map_add, add_div, pow_succ]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (k : ℝ)^(max i j) + (k : ℝ)^(max i j) :=
        add_le_add ((h₁ m hm).trans (pow_le_pow_right₀ h' (le_max_left i j)))
          ((h₂ m hm).trans (pow_le_pow_right₀ h' (le_max_right i j)))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left h (by positivity)
  | mul_X f i hf =>
    obtain ⟨d, hd⟩ := hf
    refine ⟨d + b, ?_⟩
    filter_upwards [hd] with k hk
    intro m hm
    rw [map_mul, aeval_X, ← div_mul_eq_mul_div, norm_mul, pow_add]
    exact mul_le_mul (hk m hm) (hm i) (norm_nonneg _) (by positivity)

end Q484.Height
