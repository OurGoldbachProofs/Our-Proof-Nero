import Q484.Compression.ActionMatrix

noncomputable section
namespace Q484.Compression
variable {G : Type*} {m : ℕ}

theorem truncatedProductMatrix_entry (y : G → Fin m → ℂ) (p q : G × Fin m)
    [DecidableEq G] :
    truncatedProductMatrix y p q =
      if p.1 = q.1 ∧ q.2.val ≤ p.2.val then
        y p.1 ⟨p.2.val - q.2.val, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩
      else 0 := by
  classical
  simp only [truncatedProductMatrix, Matrix.of_apply]
  by_cases h : q.2.val ≤ p.2.val
  · rw [Finset.sum_eq_single_of_mem q.2.val (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · simp [q.2.isLt, Prod.ext_iff, h]
    · intro k _ hk
      split
      · split
        · rename_i he
          exact (hk (congrArg (fun t : G × Fin m => t.2.val) he)).elim
        · rfl
      · rfl
  · rw [if_neg (fun e => h e.2)]
    refine Finset.sum_eq_zero ?_
    intro k hk
    split
    · split
      · rename_i he
        have e : k = q.2.val := congrArg (fun t : G × Fin m => t.2.val) he
        exact (h (e ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk))).elim
      · rfl
    · rfl

theorem taylorPowerDiff (z w : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (n : ℕ) : ‖z ^ n - w ^ n‖ ≤ n * R ^ (n - 1) * ‖z - w‖ := by
  have hr := (norm_nonneg z).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [show z ^ (k+1+1) - w ^ (k+1+1) =
        (z ^ (k+1) - w ^ (k+1)) * z + w ^ (k+1) * (z-w) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      refine (add_le_add (mul_le_mul ih hz (norm_nonneg _) ((norm_nonneg _).trans ih))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))).trans ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      exact le_of_eq (by ring)

def taylorMultiplier (m : ℕ) (a : G → ℂ) (z : ℂ) :=
  truncatedProductMatrix (m := m) (fun x i => a x * z ^ i.val / (i.val.factorial : ℂ))

theorem taylorMultiplier_bound (a : G → ℂ) (z : ℂ) (p q : G × Fin m) :
    ‖taylorMultiplier m a z p q‖ ≤
      ‖a p.1‖ * ‖z‖ ^ (p.2.val - q.2.val) / ((p.2.val - q.2.val).factorial : ℝ) := by
  classical
  rw [taylorMultiplier, truncatedProductMatrix_entry]
  split
  · simp [norm_div, norm_mul, norm_pow]
  · rw [norm_zero]; positivity

theorem taylorMultiplier_diff (a : G → ℂ) (z w : ℂ) (R : ℝ)
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (p q : G × Fin m) :
    ‖taylorMultiplier m a z p q - taylorMultiplier m a w p q‖ ≤
      ‖a p.1‖ * (((p.2.val - q.2.val : ℕ) : ℝ) *
        R ^ (p.2.val - q.2.val - 1) * ‖z-w‖) /
          ((p.2.val - q.2.val).factorial : ℝ) := by
  classical
  have hr := (norm_nonneg z).trans hz
  rw [taylorMultiplier, taylorMultiplier, truncatedProductMatrix_entry,
    truncatedProductMatrix_entry]
  split
  · rw [← sub_div, ← mul_sub, norm_div, norm_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (taylorPowerDiff z w R hz hw _) (norm_nonneg _)) (by positivity)
  · rw [sub_zero, norm_zero]; positivity

end Q484.Compression
