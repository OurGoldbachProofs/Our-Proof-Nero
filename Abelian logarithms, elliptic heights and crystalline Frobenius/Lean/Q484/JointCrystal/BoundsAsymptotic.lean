import Mathlib

namespace Q484.Crystal
open Real Filter

theorem frame_rate_of_ten (m : ℕ) (hm : 10 ≤ m) :
    6*(m:ℝ) + 3 + (m^4 : ℕ) ≤ (m:ℝ)^5 := by
  have hx : 10 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpow : (m:ℝ) ≤ (m:ℝ)^4 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (m:ℝ)) (by decide : 1 ≤ (4:ℕ))
  push_cast
  nlinarith only [hx, hpow, mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (m:ℝ)^4)]

theorem frame_rate_eventually :
    ∀ᶠ m : ℕ in atTop, 2*(m:ℝ) + 1 ≤ (m:ℝ)^5 ∧
      6*(m:ℝ) + 3 + (m^4 : ℕ) ≤ (m:ℝ)^5 := by
  filter_upwards [eventually_ge_atTop 10] with m hm
  have hr := frame_rate_of_ten m hm
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) (m^4)], hr⟩

theorem frame_poly_le_exp (C : ℝ) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (1 + (m:ℝ))^d ≤ exp (m:ℝ) := by
  have ht : Tendsto (fun m : ℕ => 1 + (m:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [((Real.tendsto_exp_div_pow_atTop d).comp ht).eventually
    (eventually_ge_atTop (exp 1 * C))] with m hm
  change exp 1 * C ≤ exp (1 + (m:ℝ)) / (1 + (m:ℝ))^d at hm
  rw [le_div_iff₀ (by positivity : 0 < (1 + (m:ℝ))^d), exp_add, mul_assoc] at hm
  exact le_of_mul_le_mul_left hm (exp_pos 1)

end Q484.Crystal
