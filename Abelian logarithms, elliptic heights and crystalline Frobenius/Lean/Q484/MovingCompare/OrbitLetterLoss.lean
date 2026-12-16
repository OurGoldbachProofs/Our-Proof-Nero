import Mathlib

namespace Q484.MovingCompare

theorem orbit_mul {u v x y : ℝ} (hv : 0 ≤ v)
    (hu : u ≤ (2 : ℝ)^x) (hw : v ≤ (2 : ℝ)^y) :
    u*v ≤ (2 : ℝ)^(x+y) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hu hw hv (by positivity)

theorem orbit_power {a b U W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ (2 : ℝ)^W) (h₂ : b ≤ (2 : ℝ)^W) (hw : 1 ≤ W)
    (n : ℕ) (hn : (n:ℝ) ≤ U) : (a*b)^n ≤ (2 : ℝ)^(2*U*W) := by
  have h := pow_le_pow_left₀ (mul_nonneg ha hb) (orbit_mul hb h₁ h₂) n
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ W by linarith)]))

set_option maxHeartbeats 1000000 in
theorem orbit_letter_loss {dim : ℕ} {digitSize digitError W U precision : ℝ}
    (hw : 1 ≤ W) (hu : 1 ≤ U) (hdim : (dim:ℝ) ≤ 2^W)
    (hs : 1 ≤ digitSize) (hsize : digitSize ≤ 2^W)
    (he : 0 ≤ digitError) (herr : digitError ≤ 2^(-2*precision))
    (hp : 100*U*W ≤ precision) :
    ∃ α B δ : ℝ, (∀ n : ℕ, (n:ℝ) ≤ U →
      (dim:ℝ)^n * ((n+1 : ℕ):ℝ) * digitSize^n * digitError ≤ α) ∧
      (∀ n : ℕ, (n:ℝ) ≤ U → ((dim:ℝ)*digitSize)^n + α ≤ B) ∧
      1 ≤ B ∧ 0 ≤ α ∧ (dim:ℝ)*2*B*α ≤ δ ∧ 0 ≤ δ ∧
      δ ≤ 2^(-precision-precision/2) := by
  have hw0 : 0 ≤ W := by linarith
  have hu0 : 0 ≤ U := by linarith
  have hwu := le_mul_of_one_le_left hw0 hu
  have huw := le_mul_of_one_le_right hu0 hw
  have hc := orbit_power (Nat.cast_nonneg dim) (show 0 ≤ digitSize by linarith) hdim hsize hw (U := U)
  have ht : (2:ℝ) ≤ (2:ℝ)^(1:ℝ) := by norm_num
  refine ⟨2^(2*U*W+U+(-2*precision)), 2^(2*U*W+1), 2^(-precision-precision/2),
    ?_, ?_, Real.one_le_rpow (by norm_num) (by positivity), by positivity, ?_, by positivity, le_rfl⟩
  · intro n hn
    have hlen : ((n+1 : ℕ):ℝ) ≤ (2:ℝ)^U := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hn)
      rw [Real.rpow_natCast]
      exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    rw [mul_right_comm ((dim:ℝ)^n), ← mul_pow]
    exact orbit_mul he (orbit_mul (Nat.cast_nonneg _) (hc n hn) hlen) herr
  · intro n hn
    have hα := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2*U*W+U+(-2*precision) ≤ 2*U*W by linarith)
    refine (add_le_add (hc n hn) hα).trans ?_
    rw [← mul_two, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  · refine (orbit_mul (by positivity) (orbit_mul (by positivity)
      (orbit_mul (by norm_num) hdim ht) (le_refl ((2:ℝ)^(2*U*W+1))))
      (le_refl ((2:ℝ)^(2*U*W+U+(-2*precision))))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.MovingCompare
