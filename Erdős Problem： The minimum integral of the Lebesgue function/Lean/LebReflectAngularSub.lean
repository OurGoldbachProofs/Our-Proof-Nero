import LebBase
open Real MeasureTheory Filter
open scoped Real BigOperators Interval
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

theorem angular_cont (x : Fin n → ℝ) (j : Fin n) :
    Continuous (fun y => |basis x j y|) := by
  unfold basis
  fun_prop

theorem angular_subst {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (-π)..π, |sin t| * f (cos t)) = 2 * ∫ y in (-1:ℝ)..1, f y := by
  have hc : Continuous (fun t => |sin t| * f (cos t)) := by fun_prop
  have pos : (∫ t in (0:ℝ)..π, |sin t| * f (cos t)) = ∫ y in (-1:ℝ)..1, f y := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
      (f := cos) (f' := fun t => -sin t) (fun t _ => Real.hasDerivAt_cos t)
      continuous_sin.neg.continuousOn hf
    rw [cos_zero, cos_pi, intervalIntegral.integral_symm (-1) 1] at h
    rw [← neg_inj, ← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le pi_pos.le] at ht
    simp only [Function.comp_apply, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
    ring
  have neg := intervalIntegral.integral_comp_neg (fun t => |sin t| * f (cos t))
    (a := (0:ℝ)) (b := π)
  simp only [sin_neg, abs_neg, cos_neg, neg_zero] at neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), ← neg, pos]
  ring

theorem angular_ae (y : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ι (-π) π), cos t ≠ y := by
  have skip (a : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
    exact ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (skip (arccos y)),
    ae_restrict_of_ae (skip (-arccos y))] with t ht hp hm
  rw [Set.uIoc_of_le (by linarith [pi_pos] : -π ≤ π)] at ht
  intro e
  rcases le_total 0 t with h|h
  · exact hp (e ▸ (arccos_cos h ht.2).symm)
  · have a := arccos_cos (neg_nonneg.mpr h) (by linarith [ht.1] : -t ≤ π)
    rw [cos_neg, e] at a
    exact hm (by linarith)
end Leb
