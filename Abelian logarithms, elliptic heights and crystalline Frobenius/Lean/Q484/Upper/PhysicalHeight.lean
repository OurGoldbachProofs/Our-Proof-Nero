import Mathlib

namespace Q484.Upper

/-- In the correction term two state indices and three matrix entries
cost five factors of the common bound. One extra factor covers addition. -/
theorem physicalHeight {X : Type*} [Fintype X] {W U U' R T : ℝ} {k : ℕ}
    (hW : 1 ≤ W) (hk : 6 * W ≤ (k : ℝ))
    (hX : (Fintype.card X : ℝ) ≤ (2 : ℝ)^W)
    (hU₀ : 0 ≤ U) (hU : U ≤ (2 : ℝ)^W)
    (hU₀' : 0 ≤ U') (hU' : U' ≤ (2 : ℝ)^W)
    (hR₀ : 0 ≤ R) (hR : R ≤ (2 : ℝ)^W)
    (hT : T ≤ (2 : ℝ)^W) :
    T ≤ 2^k ∧
      (Fintype.card X : ℝ)^2 * U * R * U' + T ≤ 2^k ∧
      (Fintype.card X : ℝ) * R * U' ≤ 2^k ∧
      (Fintype.card X : ℝ) * R * U ≤ 2^k := by
  have htwo : (2 : ℝ) ≤ (2 : ℝ)^W := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hW
  have hone : (1 : ℝ) ≤ (2 : ℝ)^W := by linarith
  have h₆ : ((2 : ℝ)^W)^6 ≤ (2 : ℝ)^k := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk
    rw [Real.rpow_natCast, mul_comm (6 : ℝ)] at h
    norm_num
    exact h
  have h₃ := (pow_le_pow_right₀ hone (by decide : 3 ≤ 6)).trans h₆
  have h₅ : (2 : ℝ)^W ≤ ((2 : ℝ)^W)^5 := by
    simpa using pow_le_pow_right₀ hone (by decide : 1 ≤ 5)
  refine ⟨hT.trans (h₅.trans ((pow_le_pow_right₀ hone (by decide : 5 ≤ 6)).trans h₆)),
    ?_, ?_, ?_⟩
  · calc
      _ ≤ ((2 : ℝ)^W)^2 * (2 : ℝ)^W * (2 : ℝ)^W * (2 : ℝ)^W + (2 : ℝ)^W := by
        gcongr
      _ = ((2 : ℝ)^W)^5 + (2 : ℝ)^W := by ring
      _ ≤ ((2 : ℝ)^W)^5 + ((2 : ℝ)^W)^5 := add_le_add le_rfl h₅
      _ = ((2 : ℝ)^W)^5 * 2 := by ring
      _ ≤ ((2 : ℝ)^W)^5 * (2 : ℝ)^W := mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = ((2 : ℝ)^W)^6 := (pow_succ _ 5).symm
      _ ≤ _ := h₆
  · refine le_trans ?_ h₃
    rw [show ∀ x : ℝ, x^3 = x*x*x from fun x => by ring]
    gcongr
  · refine le_trans ?_ h₃
    rw [show ∀ x : ℝ, x^3 = x*x*x from fun x => by ring]
    gcongr

end Q484.Upper
