import Mathlib
open Filter
open scoped Topology
namespace GapsApp
noncomputable section

def residueSlope (k n : ℕ) : ℝ := 4 * (n % k : ℕ) + Int.fract ((n : ℝ) * Real.sqrt 2)

def residueGap (k n : ℕ) : ℕ :=
  ⌊Real.log n + Real.sqrt (Real.log n) * residueSlope k n⌋₊ + 1

theorem slope_bounds (k n : ℕ) (hk : 0 < k) :
    0 ≤ residueSlope k n ∧ residueSlope k n ≤ 4 * k := by
  have h : ((n % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.mod_lt n hk
  unfold residueSlope
  exact ⟨add_nonneg (by positivity) (Int.fract_nonneg _), by
    linarith [Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)]⟩

theorem slope_order {k n m : ℕ} (h : n % k < m % k) :
    residueSlope k n + 1 ≤ residueSlope k m := by
  have h' : ((n % k : ℕ) : ℝ) + 1 ≤ (m % k : ℕ) := by exact_mod_cast h
  unfold residueSlope
  linarith [Int.fract_lt_one ((n : ℝ) * Real.sqrt 2),
    Int.fract_nonneg ((m : ℝ) * Real.sqrt 2)]

theorem gap_bounds (k n : ℕ) (hk : 0 < k) (hl : 0 ≤ Real.log n) :
    Real.log n + Real.sqrt (Real.log n) * residueSlope k n ≤ (residueGap k n : ℝ) ∧
    (residueGap k n : ℝ) ≤ Real.log n + Real.sqrt (Real.log n) * residueSlope k n + 1 := by
  have hn := add_nonneg hl (mul_nonneg (Real.sqrt_nonneg (Real.log n)) (slope_bounds k n hk).1)
  unfold residueGap
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨(Nat.lt_floor_add_one _).le,add_le_add (Nat.floor_le hn) le_rfl⟩

theorem mod_shift_ne {k h : ℕ} (hh : 0 < h) (hsmall : h < k) (n : ℕ) :
    n % k ≠ (n+h) % k := by
  have hr := Nat.mod_lt n (show 0 < k by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hsmall]
  by_cases hl : n % k + h < k
  · rw [Nat.mod_eq_of_lt hl]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : k ≤ n % k + h),
      Nat.mod_eq_of_lt (by omega : n % k + h - k < k)]
    omega

theorem large_root {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * (k : ℝ) + 3 < Real.sqrt (Real.log n) * c := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (eventually_gt_atTop ((4 * (k : ℝ) + 3) / c))] with n hn
  exact (div_lt_iff₀ hc).mp hn

end
end GapsApp
