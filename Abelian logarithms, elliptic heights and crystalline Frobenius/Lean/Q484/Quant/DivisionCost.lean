import Q484.Local.BallPlaces
import Q484.Quant.PowerLevel

namespace Q484.Quant
open Q484.Division Q484.Local NumberField Module Filter

theorem division_binary_cost (L : Type) [Field L] [NumberField L]
    {m k e : ℕ} {B : ℝ} (hm : 0 < m) (hB : B ≤ (m : ℝ))
    (h : (finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤ B * ((m ^ k : ℕ) : ℝ) ^ e) :
    Real.logb 2 (finrank ℚ L : ℝ) +
      Real.logb 2 |(NumberField.discr L : ℝ)| / (finrank ℚ L : ℝ) ≤
      ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hΔ : 0 < |(NumberField.discr L : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero L))
  have hd : 0 < (finrank ℚ L : ℝ) := by
    exact_mod_cast (show 0 < finrank ℚ L from Module.finrank_pos)
  have hr : 0 < Q484.Division.rootDiscr L := Real.rpow_pos_of_pos hΔ _
  have hsum : (finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤ (m : ℝ) ^ (k * e + 1) := by
    rw [pow_succ,pow_mul,mul_comm _ (m : ℝ)]
    rw [Nat.cast_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  have hprod : (finrank ℚ L : ℝ) * Q484.Division.rootDiscr L ≤ (m : ℝ) ^ (2 * (k * e + 1)) := by
    rw [Nat.mul_comm 2, pow_mul, pow_two]
    exact mul_le_mul ((le_add_of_nonneg_right hr.le).trans hsum)
      ((le_add_of_nonneg_left hd.le).trans hsum) hr.le (by positivity)
  rw [← ballThreshold_binary, ballThreshold, Real.logb, ← mul_div_assoc, ← Real.log_pow]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hd hr) hprod)
    (Real.log_nonneg (by norm_num))

theorem power_index_tendsto {u : ℕ} {C : ℝ} {Y : ℕ → ℝ} {j m : ℕ → ℕ}
    (hC : 0 < C) (hy : Tendsto Y atTop atTop)
    (hm : ∀ᶠ n in atTop, j n < u ∧ powerLevel C (Y n) (j n) ≤ (m n : ℝ)) :
    Tendsto m atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range u, b ≤ naturalLevel C (Y n) i :=
    (eventually_all_finset _).mpr fun i _ =>
      ((naturalLevel_tendsto hC i).comp hy).eventually (eventually_ge_atTop b)
  filter_upwards [hall,hm] with n hn h
  exact (hn (j n) (Finset.mem_range.mpr h.1)).trans (Nat.ceil_le.mpr h.2)

end Q484.Quant
