import Q484.Scales.TensorBudget

namespace Q484.MovingCompare
open Q484.Scales

theorem orbit_grid_p {u E : ℕ} {W R : ℝ}
    (hu : 1 ≤ u) (hR : 16*(u:ℝ)^501 ≤ R) (hW : R ≤ W) (hE : (E:ℝ) ≤ W) :
    (gridM u E : ℝ) ≤ W*R ∧ ((gridP u E + u + 2 : ℕ) : ℝ) ≤ W*R ∧
    u^400 ≤ 2*u + 2*gridM u E + 1 ∧
    (2*u + 2*gridM u E + 1)*u^3 ≤ gridP u E := by
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hu₁ : (u:ℝ) ≤ (u:ℝ)^501 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu' (by decide : 1 ≤ 501)
  have hu₃ : (u:ℝ)^3 ≤ (u:ℝ)^501 := pow_le_pow_right₀ hu' (by decide)
  have hu₄ : (u:ℝ)^400 ≤ (u:ℝ)^501 := pow_le_pow_right₀ hu' (by decide)
  have hw : 0 ≤ W := by linarith
  have hm : (gridM u E : ℝ) ≤ 2*W := by
    unfold gridM
    push_cast
    linarith
  refine ⟨hm.trans ?_, ?_, ?_, le_rfl⟩
  · rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hw
  · unfold gridP
    push_cast
    calc
      _ ≤ 7*W*(u:ℝ)^3 + 3*W := by
        rw [add_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by linarith)
      _ = W*(7*(u:ℝ)^3 + 3) := by ring
      _ ≤ W*R := mul_le_mul_of_nonneg_left (by linarith) hw
  · unfold gridM
    omega

end Q484.MovingCompare
