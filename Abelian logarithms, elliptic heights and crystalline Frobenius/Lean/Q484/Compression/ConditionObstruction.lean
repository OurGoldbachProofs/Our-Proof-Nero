import Q484.Compression.GlobalLower
import Q484.Scales.Absorption

namespace Q484.Compression
open Q484.Scales Q484.Smooth Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

theorem small_condition_obstruction {m D : ℕ → ℕ} (h : PaperScale m D)
    {a : ℝ} (ha : 0 < a) (E : ℝ) :
    ∀ᶠ i in atTop, ∀ ε B : ℝ, 0 < ε →
      ε ≤ (2 : ℝ)^(-(2 * precision a (m i) (D i))) →
      (ε ≤ 1 → ε⁻¹ ≤ B) →
      (2 : ℝ)^((m i : ℝ) * smoothR (m i)^E) < B := by
  filter_upwards [h.absorb 1 1 0 E (show 0 < 2*a by positivity),
    h.m_top.eventually (eventually_gt_atTop 0)] with i hR hm
  simp only [Real.rpow_zero, one_mul] at hR
  have hr : 0 < smoothR (m i)^E := Real.rpow_pos_of_pos (smoothR_pos _) _
  have hp : 0 < precision a (m i) (D i) := by
    unfold precision
    exact mul_pos (Nat.cast_pos.mpr hm) (hr.trans_le hR)
  have hlt : (m i : ℝ) * smoothR (m i)^E < 2 * precision a (m i) (D i) :=
    (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)).trans_lt (by
      change precision a (m i) (D i) < _
      linarith)
  intro ε B he hu hb
  have h₂ : 1 < (2 : ℝ) := by norm_num
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hu
  have h₁ : ε ≤ 1 := hu.trans (inv_le_one_of_one_le₀ (Real.one_le_rpow h₂.le (by positivity)))
  refine (Real.rpow_lt_rpow_of_exponent_lt h₂ hlt).trans_le (le_trans ?_ (hb h₁))
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le he hu

end Q484.Compression
