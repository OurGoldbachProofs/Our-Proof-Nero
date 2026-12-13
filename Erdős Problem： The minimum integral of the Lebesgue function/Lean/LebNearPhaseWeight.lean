import Mathlib

open MeasureTheory Filter
noncomputable section
namespace Leb

def phaseMajorant (n : ℕ) (s : ℝ) := Real.log n + Real.log (1 / (1 - s))

private theorem phase_log_integrable :
    IntervalIntegrable (fun s : ℝ => Real.log (1-s)) volume 0 1 := by
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1

theorem phaseMajorant_integrable (n : ℕ) :
    IntervalIntegrable (phaseMajorant n) volume 0 1 := by
  unfold phaseMajorant
  simp only [one_div, Real.log_inv, ← sub_eq_add_neg]
  exact intervalIntegrable_const.sub phase_log_integrable

theorem phaseMajorant_integral (n : ℕ) :
    (∫ s in (0:ℝ)..1, phaseMajorant n s) = Real.log n + 1 := by
  simp only [phaseMajorant, one_div, Real.log_inv, ← sub_eq_add_neg]
  rw [intervalIntegral.integral_sub intervalIntegrable_const phase_log_integrable,
    intervalIntegral.integral_comp_sub_left Real.log, integral_log]
  simp [intervalIntegral.integral_const]

theorem phaseMajorant_ge_log (n : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Real.log n ≤ phaseMajorant n s := by
  simp only [phaseMajorant, one_div, Real.log_inv]
  exact le_add_of_nonneg_right (neg_nonneg.mpr (Real.log_nonpos
    (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le)))

theorem phaseMajorant_nonneg {n : ℕ} (hn : 1 ≤ Real.log n) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ phaseMajorant n s :=
  zero_le_one.trans (hn.trans (phaseMajorant_ge_log n hs))

theorem phaseMajorant_bound {n : ℕ} (hn : 1 ≤ Real.log n) {C : ℝ} (hc : 0 ≤ C)
    {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖f s - g s‖ ≤ C * phaseMajorant n s) :
    ‖(∫ s in (0:ℝ)..1, f s) - ∫ s in (0:ℝ)..1, g s‖ ≤ C * (2 * Real.log n) := by
  rw [← intervalIntegral.integral_sub hf hg]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((phaseMajorant_integrable n).const_mul C)).trans ?_
  · rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h)
  · rw [intervalIntegral.integral_const_mul, phaseMajorant_integral]
    exact mul_le_mul_of_nonneg_left (by linarith) hc

#print axioms phaseMajorant_bound

theorem phaseMajorant_lipschitz {n : ℕ} (hn : 1 ≤ Real.log n) {C : ℝ} (hc : 0 ≤ C)
    {f : ℝ → ℝ → ℂ} (hf : ∀ t, IntervalIntegrable (f t) volume 0 1)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t, ∃ d : ℂ,
      HasDerivAt (fun v => f v s) d t ∧ ‖d‖ ≤ C * phaseMajorant n s)
    (t u : ℝ) :
    ‖(∫ s in (0:ℝ)..1, f t s) - ∫ s in (0:ℝ)..1, f u s‖ ≤
      (C * |t-u|) * (2 * Real.log n) := by
  apply phaseMajorant_bound hn (mul_nonneg hc (abs_nonneg _)) (hf t) (hf u)
  intro s hs
  have b : ∀ v : ℝ, ‖deriv (fun x => f x s) v‖ ≤ C * phaseMajorant n s := by
    intro v
    obtain ⟨d,hd,hb⟩ := h s hs v
    rw [hd.deriv]
    exact hb
  have diff : ∀ v : ℝ, DifferentiableAt ℝ (fun x => f x s) v := by
    intro v
    obtain ⟨_,hd,_⟩ := h s hs v
    exact hd.differentiableAt
  rw [mul_right_comm C, ← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => diff v) (fun v _ => b v) (Set.mem_univ u) (Set.mem_univ t)

#print axioms phaseMajorant_lipschitz
end Leb
