import Q484.Smooth.ExpDen

namespace Q484.Smooth

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Rows are outputs. Every multiplication raises the auxiliary degree. -/
theorem smooth_power_degree (A : Matrix ι ι K) (deg : ι → ℕ)
    (h : ∀ i j, A i j ≠ 0 → deg j < deg i) (n : ℕ) (i j : ι)
    (hne : (A ^ n) i j ≠ 0) : deg j + n ≤ deg i := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simp [hij]
    · simp [Matrix.one_apply, hij] at hne
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hp := ih i k (left_ne_zero_of_mul hk)
    have hq := h k j (right_ne_zero_of_mul hk)
    omega

theorem smooth_truncate (A : Matrix ι ι K) (deg : ι → ℕ) (T : ℕ)
    (h : ∀ i j, A i j ≠ 0 → deg j < deg i)
    (ht : ∀ i, deg i < T) : A ^ T = 0 := by
  ext i j
  change (A ^ T) i j = 0
  by_contra hn
  have := smooth_power_degree A deg h T i j hn
  have := ht i
  omega

end Q484.Smooth
