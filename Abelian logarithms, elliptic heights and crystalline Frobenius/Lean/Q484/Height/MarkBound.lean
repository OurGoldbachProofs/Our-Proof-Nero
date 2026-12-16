import Q484.Height.MarkTensor

namespace Q484.Height
open Q484.Crystal Q484.Readout Matrix

variable {I J : Type}

theorem markAct_bound (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ)
    {M : ℝ} (hm : 1 ≤ M) (he : ‖e‖ ≤ M) (hn : ‖1 / n‖ ≤ M)
    (hu : ∀ i, ‖(u i).1‖ ≤ M) (hv : ∀ i, ‖(u i).2‖ ≤ M)
    (hc : ∀ j, ‖c j‖ ≤ M) (w : Col I J → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (i : Col I J) : ‖markAct fst snd e n u c w i‖ ≤ 5 * M ^ 2 := by
  have hm0 : 0 ≤ M := by linarith
  have hm2 : M ≤ M ^ 2 := by nlinarith
  have hmul (k : Col I J) (z : ℂ) (hz : ‖z‖ ≤ M) : ‖w k * z‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw k) (norm_nonneg z)).trans (by simpa using hz)
  cases i with
  | log i a =>
    simp only [markAct]
    refine (norm_sub_le _ _).trans ((add_le_add (hw _) (hmul _ _ ?_)).trans ?_)
    · split
      · exact hu i
      · exact hv i
    · linarith
  | center j =>
    have hd := (norm_sub_le _ _).trans (add_le_add
      (hmul (.log (fst j) 0) _ (hv (snd j))) (hmul (.log (fst j) 1) _ (hu (snd j))))
    have hprod := mul_le_mul he hd (norm_nonneg _) hm0
    rw [← norm_mul] at hprod
    have hlast := mul_le_mul (hmul .scalar _ (hc j)) hn (norm_nonneg _) hm0
    rw [← norm_mul, mul_one_div] at hlast
    simp only [markAct]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hw _) hprod)) hlast).trans ?_)
    linarith
  | scalar => exact (hw .scalar).trans (by linarith)
  | fixed a b => exact (hw (.fixed a b)).trans (by linarith)
  | moving a b => exact (hw (.moving a b)).trans (by linarith)

theorem markMatrix_bound [Fintype (Col I J)] [DecidableEq (Col I J)]
    (fst snd : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ)
    {M : ℝ} (hm : 1 ≤ M) (he : ‖e‖ ≤ M) (hn : ‖1 / n‖ ≤ M)
    (hu : ∀ i, ‖(u i).1‖ ≤ M) (hv : ∀ i, ‖(u i).2‖ ≤ M)
    (hc : ∀ j, ‖c j‖ ≤ M) (i j : Col I J) :
    ‖markMatrix fst snd e n u c i j‖ ≤ 5 * M ^ 2 := by
  rw [markMatrix, LinearMap.toMatrix'_apply]
  apply markAct_bound fst snd e n u c hm he hn hu hv hc
  intro k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

end Q484.Height
