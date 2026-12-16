import Mathlib

namespace Q473Plus.Effect.MinimaBox

theorem ratio (μ : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) {r : ℕ}
    (positive : ∀ i < r, 0 < μ i) (mono : Monotone μ)
    (small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    (M : ℝ) * μ j ≤ (M : ℝ) ^ r * μ i := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have bound : μ j ≤ (M : ℝ) ^ j * μ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (small j hj).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
  calc
    _ ≤ (M : ℝ) * (M ^ j * μ 0) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (M : ℝ) ^ (j + 1) * μ 0 := by rw [pow_succ', mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hm hj) (mono (Nat.zero_le _))
      (positive 0 (by omega)).le (by positivity)

theorem coefficient {r M : ℕ} (μ : ℕ → ℝ) (hM : 1 ≤ M)
    (positive : ∀ i < r, 0 < μ i) (mono : Monotone μ)
    (small : ∀ i, i + 1 < r → μ (i + 1) ≤ M * μ i)
    {i j : ℕ} (hi : i < r) (hj : j < r) (volume product c : ℝ)
    (hv : 0 < volume) (hp : product ≤ (r : ℝ) ^ r * volume)
    (cramer : |c| * (volume * μ i) ≤ (M : ℝ) * μ j * product) :
    |c| ≤ (r : ℝ) ^ r * (M : ℝ) ^ r := by
  apply le_of_mul_le_mul_right _ (mul_pos hv (positive i hi))
  refine cramer.trans ?_
  calc
    _ ≤ (M : ℝ) * μ j * ((r : ℝ) ^ r * volume) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (positive j hj).le)
    _ ≤ ((M : ℝ) ^ r * μ i) * ((r : ℝ) ^ r * volume) :=
      mul_le_mul_of_nonneg_right (ratio μ M hM positive mono small hi hj) (by positivity)
    _ = _ := by ring

end Q473Plus.Effect.MinimaBox
