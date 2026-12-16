import Mathlib

namespace Q484.Mixed

variable {K : Type*} [Field K]

/-- The local cost of adjoining both Laurent generators. -/
noncomputable def toricCost (w : AbsoluteValue K ℝ) (y : K) : ℝ :=
  max 0 (Real.log (max (w y) (w y⁻¹)))

theorem toricCost_eq (w : AbsoluteValue K ℝ) (y : K) (hy : y ≠ 0) :
    toricCost w y = |Real.log (w y)| := by
  have hp : 0 < w y := w.pos hy
  unfold toricCost
  rw [map_inv₀]
  rcases le_total (w y) (w y)⁻¹ with h | h
  · have hl := Real.log_le_log hp h
    rw [Real.log_inv] at hl
    rw [max_eq_right h, Real.log_inv, max_eq_right (by linarith : 0 ≤ -Real.log (w y)),
      abs_of_nonpos (by linarith)]
  · have hl := Real.log_le_log (inv_pos.mpr hp) h
    rw [Real.log_inv] at hl
    rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ Real.log (w y)),
      abs_of_nonneg (by linarith)]

theorem toricCost_root_le (w : AbsoluteValue K ℝ) {N j : ℕ} (hN : 0 < N)
    (hj : j ≤ N) {y α : K} (ha : α ≠ 0) (he : y ^ N = α ^ j) :
    toricCost w y ≤ |Real.log (w α)| := by
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow hN.ne'] at he
    exact pow_ne_zero j ha he.symm
  have hl := congrArg (fun z : K => Real.log (w z)) he
  change Real.log (w (y ^ N)) = Real.log (w (α ^ j)) at hl
  rw [map_pow, map_pow, Real.log_pow, Real.log_pow] at hl
  rw [toricCost_eq w y hy]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by exact_mod_cast hN)
  calc
    (N : ℝ) * |Real.log (w y)| = |(N : ℝ) * Real.log (w y)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    _ = (j : ℝ) * |Real.log (w α)| := by
      rw [hl, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    _ ≤ (N : ℝ) * |Real.log (w α)| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _)

theorem toricCost_unit_zero (w : AbsoluteValue K ℝ) {N j : ℕ} (hN : 0 < N)
    (hj : j ≤ N) {y α : K} (hu : w α = 1) (he : y ^ N = α ^ j) :
    toricCost w y = 0 := by
  have ha : α ≠ 0 := by
    intro hz
    simp [hz] at hu
  have h := toricCost_root_le w hN hj ha he
  rw [hu, Real.log_one, abs_zero] at h
  exact le_antisymm h (le_max_left _ _)

theorem toricCost_pure_zero (w : AbsoluteValue K ℝ) {N : ℕ} (hN : 0 < N)
    {y : K} (he : y ^ N = 1) : toricCost w y = 0 :=
  toricCost_unit_zero w hN (Nat.le_refl N) (α := 1) (map_one w) (by simpa using he)

theorem toricCost_weighted_rows {V R : Type*} (places : Finset V)
    (rows : Finset R) (hr : rows.Nonempty) (w : V → AbsoluteValue K ℝ)
    (weight : V → ℝ) (hw : ∀ v ∈ places, 0 ≤ weight v)
    {N : ℕ} (hN : 0 < N) (j : R → ℕ) (hj : ∀ r ∈ rows, j r ≤ N)
    (y : R → K) {α : K} (ha : α ≠ 0) (he : ∀ r ∈ rows, y r ^ N = α ^ j r) :
    (∑ v ∈ places, weight v * rows.sup' hr (fun r => toricCost (w v) (y r))) ≤
      ∑ v ∈ places, weight v * |Real.log (w v α)| := by
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (hw v hv)
  apply Finset.sup'_le
  intro r h
  exact toricCost_root_le (w v) hN (hj r h) ha (he r h)

end Q484.Mixed
