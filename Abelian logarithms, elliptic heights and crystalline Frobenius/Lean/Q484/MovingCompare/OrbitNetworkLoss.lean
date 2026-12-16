import Mathlib

namespace Q484.MovingCompare

set_option maxHeartbeats 1800000 in
theorem orbit_network_loss {n U bits dim entries wave : ℕ} {B₀ T R₀ δ W : ℝ}
    (hW : 1 ≤ W) (hU : 1 ≤ U) (hn : n+1 ≤ U) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hB : B₀ ≤ (2:ℝ)^W) (hT : T ≤ (2:ℝ)^W) (hR₀ : R₀ ≤ (2:ℝ)^W)
    (hdim : (dim:ℝ) ≤ (2:ℝ)^W) (hentry : (entries:ℝ) ≤ (2:ℝ)^W)
    (hwave : (wave:ℝ) ≤ (2:ℝ)^W) :
    ∃ P R C loss : ℝ, 0 ≤ P ∧ 0 ≤ C ∧ R₀ ≤ R ∧
      (wave:ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((dim:ℝ) * 2 * (B₀ + δ))) ≤ P ∧
      P * (B₀ + δ) + T ≤ R ∧
      (dim:ℝ) * R * ((dim:ℝ)^n * (n+1 : ℕ) * R^n) * P ≤ C ∧
      (entries:ℝ) * C ≤ (2 : ℝ)^loss ∧ loss ≤ 100 * U * W ∧
      0 ≤ R ∧ R ≤ (2:ℝ)^(20*W) := by
  let A := (2:ℝ)^W
  have h₂ : 2 ≤ A := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hW
  have h₁ : 1 ≤ A := by linarith
  have h₀ : 0 ≤ A := zero_le_one.trans h₁
  have hb : B₀ + δ ≤ A^2 := by
    change B₀ ≤ A at hB
    nlinarith only [hB, hd', h₂]
  have hf : 1 + 2 / (2:ℝ)^bits ≤ A^2 := by
    have h : 2 / (2:ℝ)^bits ≤ 2 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    nlinarith only [h, h₂]
  have hl : ((n+1 : ℕ) : ℝ) ≤ A^n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ n)
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  refine ⟨A^7, A^10, A^(18+12*n), W * ((19+12*n : ℕ):ℝ),
    by positivity, by positivity, hR₀.trans ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_⟩
  · simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 10)
  · calc
      _ ≤ (wave:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((dim:ℝ) * 2 * A^2)) := by
        gcongr
      _ ≤ A * (A^2 * (A * A * A^2)) := by gcongr
      _ = A^7 := by ring
  · have ht : T ≤ A^9 := hT.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 9))
    calc
      _ ≤ A^7 * A^2 + A^9 := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) ht
      _ = 2 * A^9 := by ring
      _ ≤ A * A^9 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = A^10 := by ring
  · calc
      _ ≤ A * A^10 * (A^n * A^n * (A^10)^n) * A^7 := by gcongr
      _ = A^(18+12*n) := by rw [pow_add, pow_mul]; ring
  · rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right hentry (by positivity : 0 ≤ A^(18+12*n))).trans ?_
    change A * A^(18+12*n) ≤ A^(19+12*n)
    rw [← pow_succ', show 18+12*n+1 = 19+12*n by omega]
  · have hn' : ((19+12*n : ℕ):ℝ) ≤ 100 * (U:ℝ) := by
      exact_mod_cast (show 19+12*n ≤ 100*U by omega)
    rw [mul_comm W]
    exact mul_le_mul_of_nonneg_right hn' (by linarith)
  · rw [mul_comm (20:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_cast
    exact pow_le_pow_right₀ h₁ (by decide : 10 ≤ 20)

end Q484.MovingCompare
