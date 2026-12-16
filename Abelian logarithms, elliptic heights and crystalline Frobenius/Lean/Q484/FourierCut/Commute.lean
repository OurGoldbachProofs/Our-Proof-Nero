import Mathlib

open MeasureTheory Set

namespace Q484.FourierCut
noncomputable section

variable {d : ℕ} {r : ℝ} {F : (Fin d → ℝ) → ℂ}

def axisAvg (r : ℝ) (i : Fin d) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (2 * r)⁻¹ • ∫ t in -r..r, F (x + Pi.single i t)

theorem axisSingle_continuous (i : Fin d) :
    Continuous (fun t : ℝ => (Pi.single i t : Fin d → ℝ)) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same]
    exact continuous_id
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

theorem axisAvg_continuous (r : ℝ) (i : Fin d) (hF : Continuous F) :
    Continuous (axisAvg r i F) := by
  have hc : Continuous (Function.uncurry (fun x t => F (x + Pi.single i t))) :=
    hF.comp (continuous_fst.add ((axisSingle_continuous i).comp continuous_snd))
  exact (show Continuous (fun _ : Fin d → ℝ => (2 * r)⁻¹) from continuous_const).smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc (-r) r)

theorem axisAvg_norm_le (hr : 0 < r) (i : Fin d) {M : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ M) (x : Fin d → ℝ) : ‖axisAvg r i F x‖ ≤ M := by
  have h : 0 < 2 * r := by positivity
  rw [axisAvg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    inv_mul_le_iff₀ h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    (fun t _ => hF (x + Pi.single i t))).trans ?_
  rw [sub_neg_eq_add, ← two_mul, abs_of_pos h, mul_comm]

theorem axisAvg_comm (hr : 0 < r) (i j : Fin d) (hF : Continuous F) :
    axisAvg r i (axisAvg r j F) = axisAvg r j (axisAvg r i F) := by
  funext x
  have hc : Continuous (Function.uncurry
      (fun t s : ℝ => F (x + Pi.single i t + Pi.single j s))) :=
    hF.comp ((continuous_const.add ((axisSingle_continuous i).comp continuous_fst)).add
      ((axisSingle_continuous j).comp continuous_snd))
  have hi : IntegrableOn (Function.uncurry
      (fun t s : ℝ => F (x + Pi.single i t + Pi.single j s)))
      (uIoc (-r) r ×ˢ uIoc (-r) r) volume := by
    rw [uIoc_of_le (show -r ≤ r by linarith)]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -r) (b := r)).prod (isCompact_Icc (a := -r) (b := r)))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [axisAvg, intervalIntegral.integral_smul]
  rw [intervalIntegral_intervalIntegral_swap hi]
  have reorder (t s : ℝ) :
      x + Pi.single i t + Pi.single j s = x + Pi.single j s + Pi.single i t :=
    add_right_comm _ _ _
  simp only [reorder]

end
end Q484.FourierCut
