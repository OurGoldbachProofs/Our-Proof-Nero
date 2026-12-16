import Q484.Smooth.TensorJet

namespace Q484.Smooth

variable {d J : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

theorem multiJet_entry_bound (z : Fin d → ℂ) (a : JetIndex d J)
    {ρ H : ℝ} (hH : 0 ≤ H) (hr : 1 + ρ ≤ Real.exp H)
    (hz : ∀ j, ‖z j‖ ≤ ρ) :
    ‖multiJetColumn J z a‖ ≤ Real.exp (J * H) := by
  change ‖jetCoeff z a.val‖ ≤ _
  rw [jetCoeff, norm_prod]
  calc
    _ ≤ ∏ j, Real.exp H ^ a.val j := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hf : (1 : ℝ) ≤ (a.val j).factorial := by
        exact_mod_cast Nat.factorial_pos (a.val j)
      exact (div_le_self (by positivity) hf).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hz j]) _)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr a.property.le) hH)

theorem tensorJet_entry_bound (z : R → Fin d → ℂ) (a : R → JetIndex d J)
    {ρ H : ℝ} (hH : 0 ≤ H) (hr : 1 + ρ ≤ Real.exp H)
    (hz : ∀ r j, ‖z r j‖ ≤ ρ) :
    ‖tensorJetColumn J z a‖ ≤ Real.exp (J * H) ^ Fintype.card R := by
  rw [tensorJetColumn, norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun r _ => multiJet_entry_bound (z r) (a r) hH hr (hz r))) ?_
  simp

theorem tensorJet_column_sum (J : ℕ) (z : R → Fin d → ℂ)
    {ρ H : ℝ} (hH : 0 ≤ H) (hr : 1 + ρ ≤ Real.exp H)
    (hz : ∀ r j, ‖z r j‖ ≤ ρ) :
    (∑ a, ‖tensorJetColumn J z a‖) ≤
      ((J : ℝ)^d * Real.exp (J * H)) ^ Fintype.card R := by
  let e : JetIndex d J → Fin d → Fin J := fun a j =>
    ⟨a.val j, lt_of_le_of_lt (Finset.single_le_sum (f := a.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) a.property⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))
  have hc : Fintype.card (JetIndex d J) ≤ J ^ d := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective e he
  refine le_trans (Finset.sum_le_sum (fun a _ =>
    tensorJet_entry_bound z a hH hr hz)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.pow_le_pow_left hc (Fintype.card R)) (by positivity)

end Q484.Smooth
