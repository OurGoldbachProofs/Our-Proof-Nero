import Mathlib
namespace Q484.General

theorem physical_rank_budget {R : ℝ} (hR : 1 ≤ R)
    {bad G X cc factors correction len bound : ℕ}
    (hbad : bad * ⌊R⌋₊^40 ≤ 2*G)
    (hcorr : (correction:ℝ) * R^29 ≤ X * (8*(cc:ℝ)))
    (hlen : len ≤ bound) :
    bad * ⌊R⌋₊^29 ≤ G * 2 ∧
    ∀ rank : ℕ, rank * ⌊R⌋₊^29 ≤ len * (X * (factors * 2) + correction * ⌊R⌋₊^29) →
      rank ≤ bound * (X * (factors * 2 + 8*cc)) / ⌊R⌋₊^29 := by
  have hf : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hR
  constructor
  · rw [mul_comm G]
    exact (Nat.mul_le_mul_left bad (Nat.pow_le_pow_right hf (by decide : 29 ≤ 40))).trans hbad
  intro rank hr
  have hc : correction * ⌊R⌋₊^29 ≤ X * (8*cc) := by
    have h : (⌊R⌋₊:ℝ)^29 ≤ R^29 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
    exact_mod_cast (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg correction)).trans hcorr
  apply (Nat.le_div_iff_mul_le (pow_pos hf _)).mpr
  rw [Nat.mul_add X]
  exact hr.trans (Nat.mul_le_mul hlen (Nat.add_le_add_left hc _))
end Q484.General
