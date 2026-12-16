import Mathlib

namespace Q484.ExtensionsFull

theorem pointLoss {X R δ α : ℝ} {U dim steps : ℕ}
    (hx : 4 ≤ X) (hu : 1 ≤ U) (hdim : (dim : ℝ) ≤ X)
    (hs : steps ≤ U) (hsx : ((steps+1 : ℕ) : ℝ) ≤ X)
    (hr : 0 ≤ R) (hR : R ≤ X^12) (hd : 0 ≤ δ) (hδ : δ ≤ X^(4*U)*α)
    (ha : 0 ≤ α) :
    (dim : ℝ) * R * ((dim : ℝ)^steps * ((steps+1 : ℕ) : ℝ) * R^steps) * δ ≤
      X^(40*U)*α := by
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 ≤ X := by linarith
  calc
    _ ≤ X * X^12 * (X^steps * X * (X^12)^steps) * (X^(4*U)*α) := by gcongr
    _ = X^(1+12+(steps+1+12*steps)+4*U)*α := by
      rw [← mul_assoc, ← pow_mul, pow_add X (1+12+(steps+1+12*steps)),
        pow_add X (1+12), pow_add X (steps+1), pow_add X steps, pow_add X 1 12, pow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx₁ (by omega)) ha

theorem pointCoreBound {X B₁ : ℝ} {U waves bits core length : ℕ}
    (hx : 4 ≤ X) (hu : 1 ≤ U) (hw : (waves:ℝ) ≤ X)
    (hc : (core:ℝ) ≤ X) (hb : 0 ≤ B₁) (hB : B₁ ≤ X) (hl : length ≤ U) :
    (waves:ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((core:ℝ) * B₁)^length) ≤ X^(4*U) := by
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 ≤ X := by linarith
  have hC : 1 + 2 / (2 : ℝ)^bits ≤ X := by
    have h := div_le_self (by norm_num : (0:ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := bits))
    linarith
  calc
    _ ≤ X * (X * (X*X)^length) := by gcongr
    _ = X^(1+(1+2*length)) := by
      rw [pow_add X 1, pow_add X 1, pow_mul, pow_one, sq]
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by omega)

end Q484.ExtensionsFull
