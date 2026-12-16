import Q484.HeightGrid.SeriesDenom
import Q484.HeightGrid.NodesFixed
import Q484.Scales.UpperBudget

namespace Q484.HeightGrid
open NumberField Module Q484.Scales

def jetLength (c cut degree jet : ℕ) : ℕ :=
  cut + degree + jet + (c+1)*cut + jet + (cut + degree + jet) + 1

theorem jetDenominator_log_bound {base N c cut degree jet b H : ℕ}
    (hb : 0 < base) (hN : 0 < N) (hf : 0 < b)
    (h₁ : base ≤ H) (h₂ : N ≤ H) (h₃ : (c+1)*cut ≤ H) (h₄ : jet ≤ H) (h₅ : b ≤ H) :
    Real.logb 2 ((jetDenominator base N c cut degree jet * b : ℕ) : ℝ) ≤
      jetLength c cut degree jet * Real.logb 2 (H : ℝ) := by
  have h : jetDenominator base N c cut degree jet * b ≤ H ^ jetLength c cut degree jet := by
    unfold jetDenominator jetLength
    rw [pow_succ, pow_add H (_ + jet) (cut + degree + jet),
      pow_add H (_ + (c+1)*cut) jet, pow_add H (cut + degree + jet) ((c+1)*cut)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _)
        ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h₃ _)))
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h₄ _)))
      (Nat.pow_le_pow_left h₂ _)) h₅
  rw [← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (Nat.mul_pos (jetDenominator_pos hb hN _ _ _ _) hf))
    (by exact_mod_cast h)

theorem jetDenominator_disc_budget {F : Type} [Field F] [NumberField F]
    {base N c cut degree jet b H t q : ℕ} {charge : ℝ}
    (hb : 0 < base) (hN : 0 < N) (hf : 0 < b)
    (h₁ : base ≤ H) (h₂ : N ≤ H) (h₃ : (c+1)*cut ≤ H) (h₄ : jet ≤ H) (h₅ : b ≤ H)
    (field : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) ≤ charge / 3)
    (hq : (q : ℝ) ≤ charge / 3)
    (size : (t : ℝ) * (jetLength c cut degree jet * Real.logb 2 (H : ℝ)) ≤ charge / 3) :
    Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * Real.logb 2 ((jetDenominator base N c cut degree jet * b : ℕ) : ℝ) ≤ charge := by
  have h := (mul_le_mul_of_nonneg_left
    (jetDenominator_log_bound (degree := degree) hb hN hf h₁ h₂ h₃ h₄ h₅)
    (Nat.cast_nonneg t)).trans size
  linarith only [field, hq, h]

end Q484.HeightGrid
