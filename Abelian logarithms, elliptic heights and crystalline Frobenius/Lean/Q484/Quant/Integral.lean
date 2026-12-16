import Q484.Quant.Countersequence

namespace Q484.Quant

open Filter MvPolynomial

variable {ι : Type*} [Fintype ι]

noncomputable def coeffHeight (f : MvPolynomial ι ℤ) : ℝ :=
  max 2 ((f.support.sup fun m => (f.coeff m).natAbs : ℕ) : ℝ)

theorem coeffHeight_min (f : MvPolynomial ι ℤ) : 2 ≤ coeffHeight f := le_max_left _ _

theorem coeffHeight_bound (f : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    |(f.coeff m : ℝ)| ≤ coeffHeight f := by
  by_cases hm : m ∈ f.support
  · refine le_trans ?_ (le_max_right _ _)
    have h := Finset.le_sup (f := fun m => (f.coeff m).natAbs) hm
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  · rw [mem_support_iff, not_not] at hm
    rw [hm,Int.cast_zero,abs_zero]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2) (coeffHeight_min f)

theorem coeffHeight_le {f : MvPolynomial ι ℤ} {H : ℝ} (hH : 2 ≤ H)
    (hh : ∀ m, |(f.coeff m : ℝ)| ≤ H) : coeffHeight f ≤ H := by
  apply max_le hH
  by_cases h : f.support.Nonempty
  · obtain ⟨m,_,hm⟩ := Finset.exists_mem_eq_sup f.support h (fun m => (f.coeff m).natAbs)
    rw [hm]
    simpa using hh m
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty]
    change ((0 : ℕ) : ℝ) ≤ H
    simpa using (le_trans (by norm_num : (0 : ℝ) ≤ 2) hH)

/-- The height cutoff may be any upper bound at least two. -/
theorem integral_countersequence (r : ℕ) {E : ℝ} (he : 0 ≤ E)
    (cost : MvPolynomial ι ℤ → ℝ)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : MvPolynomial ι ℤ,
      f ≠ 0 → f.totalDegree ≤ r → ∀ H : ℝ, 2 ≤ H →
      (∀ m, |(f.coeff m : ℝ)| ≤ H) →
      cost f ≤ (2 : ℝ) ^ (c * Real.log H ^ E)) :
    ∃ f : ℕ → MvPolynomial ι ℤ, Tendsto (fun n => coeffHeight (f n)) atTop atTop ∧
      ∀ n, f n ≠ 0 ∧ (f n).totalDegree ≤ r ∧ 2 ≤ coeffHeight (f n) ∧
        (2 : ℝ) ^ (Real.log (coeffHeight (f n)) ^ E) < cost (f n) := by
  apply polynomial_countersequence r E coeffHeight cost coeffHeight_bound
  rintro ⟨c,hc,hf⟩
  apply h
  refine ⟨c,hc,?_⟩
  intro f hne hr H hH hh
  have hmin := coeffHeight_min f
  have h1 : 1 ≤ coeffHeight f := by linarith
  refine (hf f hne hr hmin).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg h1)
      (Real.log_le_log (by linarith) (coeffHeight_le hH hh)) he) hc.le)

end Q484.Quant
