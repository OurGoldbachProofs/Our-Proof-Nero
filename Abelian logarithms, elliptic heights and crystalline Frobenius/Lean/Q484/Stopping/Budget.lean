import Q484.Stopping.Conditioning

namespace Q484.Stopping

private theorem factorial_exp_le (n : ℕ) (M : ℝ) (h : (n : ℝ) ≤ Real.exp M) :
    (n.factorial : ℝ) ≤ Real.exp (n * M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      add_mul _ _ M, one_mul, Real.exp_add, mul_comm (Real.exp _)]
    rw [Nat.cast_succ] at h
    exact mul_le_mul h (ih (by linarith)) (Nat.cast_nonneg _) (Real.exp_pos _).le

/-- Finite version of the log norm budget on the inverse jet entries.
At the stopping level M is log m and A is 3 log m. -/
theorem jet_entry_budget (m n d t : ℕ) (M A B R C : ℝ)
    (hn : n ≤ m) (hd : d ≤ m) (hm : (m : ℝ) ≤ Real.exp M)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hr : 1 + R ≤ Real.exp C) (ht : t * B ≤ m * M) :
    (n.factorial : ℝ) * (Real.exp (d * A + t * B) * (1 + R)^d) ≤
      Real.exp (m * (2 * M + A + C)) := by
  have hn' : (n : ℝ) ≤ m := Nat.cast_le.mpr hn
  have hd' : (d : ℝ) ≤ m := Nat.cast_le.mpr hd
  have hf := factorial_exp_le n M (hn'.trans hm)
  have hp : (1 + R)^d ≤ Real.exp (d * C) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hr _
  calc
    _ ≤ Real.exp (n * M) * (Real.exp (d * A + t * B) * Real.exp (d * C)) :=
      mul_le_mul hf (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hn' hM, mul_le_mul_of_nonneg_right hd' hA,
        mul_le_mul_of_nonneg_right hd' hC]

end Q484.Stopping
