import Q484.Main.StopSpace

namespace Q484.Quant
open Q484.Stopping Q484.Main Q484.Readout

/-- For the height test in choose_stage only the first u entries are used. -/
theorem stage_row_height {u : ℕ} (y : ℕ → ℝ) (hy : MonotoneOn y (Set.Iio u))
    {H0 : ℝ} (hc : 4 ≤ H0) {j : ℕ} (hj : j ≤ u) :
    ∀ i < j, (⌊(2 : ℝ) ^ (4 * y i)⌋₊ : ℤ) ≤
      ((2 ^ (if j = 0 then ⌈H0⌉₊ else ⌈H0 * (1 + y (j - 1))⌉₊) : ℕ) : ℤ) := by
  intro i hi
  rw [if_neg (show j ≠ 0 by omega)]
  have hm : y i ≤ y (j - 1) :=
    hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by omega)
  have he : 4 * y i ≤ (⌈H0 * (1 + y (j - 1))⌉₊ : ℝ) := by
    by_cases hp : 0 ≤ 1 + y (j - 1)
    · refine le_trans ?_ (Nat.le_ceil _)
      exact (show 4 * y i ≤ 4 * (1 + y (j - 1)) by linarith).trans
        (mul_le_mul_of_nonneg_right hc hp)
    · exact (show 4 * y i ≤ 0 by linarith).trans (Nat.cast_nonneg _)
  have hb := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) he
  rw [Real.rpow_natCast] at hb
  have hh := (Nat.floor_le (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (4 * y i))).trans hb
  exact_mod_cast hh

/-- The bound holds uniformly with H0 = 4 and every larger constant. -/
theorem stage_rows {σ : Type} [Fintype σ] [DecidableEq σ] {k u : ℕ}
    (h : (Fin k → σ) → ℂ) (y ε : ℕ → ℝ) (hy : MonotoneOn y (Set.Iio u))
    {H0 : ℝ} (hc : 4 ≤ H0) {j : ℕ} (hj : j ≤ u) :
    ∀ f ∈ stageForms (symmetryForms σ k) h
      (fun i => (⌊(2 : ℝ) ^ (4 * y i)⌋₊ : ℤ)) ε j,
      ∀ a, (f a).natAbs ≤
        2 ^ (if j = 0 then ⌈H0⌉₊ else ⌈H0 * (1 + y (j - 1))⌉₊) := by
  intro f hf a
  rcases hf with hs | ⟨i, hi, hnorm, _⟩
  · exact (symmetric_form_bound hs a).trans (one_le_pow₀ (by norm_num))
  · have hh := (hnorm a).trans (stage_row_height y hy hc hj i hi)
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh

end Q484.Quant
