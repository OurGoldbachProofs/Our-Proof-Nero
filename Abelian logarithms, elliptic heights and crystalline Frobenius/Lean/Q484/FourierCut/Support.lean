import Q484.FourierCut.AxisBase

open MeasureTheory
open scoped ENNReal

namespace Q484.FourierCut

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (step : Ω → E) (f : E → ℝ)

/-- Each step averages translates by a random displacement. -/
def smoothIter : ℕ → E → ℝ
  | 0, x => f x
  | q + 1, x => ∫ ω, smoothIter q (x - step ω) ∂μ

variable [IsProbabilityMeasure μ]

theorem smoothIter_range (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (q : ℕ) (x : E) : smoothIter μ step f q x ∈ Set.Icc (0 : ℝ) 1 := by
  induction q generalizing x with
  | zero => exact hf x
  | succ q ih =>
    rw [smoothIter]
    constructor
    · exact integral_nonneg fun ω => (ih (x - step ω)).1
    · calc
        _ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun ω => (ih (x - step ω)).1)
            (integrable_const _)
            (Filter.Eventually.of_forall fun ω => (ih (x - step ω)).2)
        _ = 1 := by simp

/-- The full displacement after q averages lies within the closed qR-ball. -/
theorem smoothIter_const {R c : ℝ} (hs : ∀ᵐ ω ∂μ, ‖step ω‖ ≤ R)
    (q : ℕ) (x : E) (hf : ∀ y, dist y x ≤ (q : ℝ) * R → f y = c) :
    smoothIter μ step f q x = c := by
  induction q generalizing x with
  | zero => exact hf x (by simp)
  | succ q ih =>
    rw [smoothIter]
    calc
      _ = ∫ _ω, c ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs] with ω hω
        apply ih (x - step ω)
        intro y hy
        apply hf
        have hd : dist (x - step ω) x ≤ R := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hω
        push_cast
        linarith [dist_triangle y (x - step ω) x]
      _ = c := by simp

theorem smoothIter_one {R r : ℝ} (hs : ∀ᵐ ω ∂μ, ‖step ω‖ ≤ R)
    (q : ℕ) (x : E) (hf : ∀ y, ‖y‖ ≤ r → f y = 1)
    (hx : ‖x‖ + (q : ℝ) * R ≤ r) : smoothIter μ step f q x = 1 := by
  apply smoothIter_const μ step f hs q x
  intro y hy
  apply hf
  rw [dist_eq_norm] at hy
  linarith [norm_sub_norm_le y x]

theorem smoothIter_zero {R r : ℝ} (hs : ∀ᵐ ω ∂μ, ‖step ω‖ ≤ R)
    (q : ℕ) (x : E) (hf : ∀ y, r < ‖y‖ → f y = 0)
    (hx : r + (q : ℝ) * R < ‖x‖) : smoothIter μ step f q x = 0 := by
  apply smoothIter_const μ step f hs q x
  intro y hy
  apply hf
  rw [dist_comm, dist_eq_norm] at hy
  linarith [norm_sub_norm_le x y]

variable {d : ℕ} {r : ℝ}

theorem axisIter_const (hr : 0 < r) (i : Fin d) (q : ℕ)
    (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (c : ℂ)
    (hf : ∀ t : ℝ, |t| ≤ (q : ℝ) * r → F (x + Pi.single i t) = c) :
    ((axisAvg r i)^[q] F) x = c := by
  induction q generalizing x with
  | zero =>
    simpa using hf 0 (by simp)
  | succ q ih =>
    rw [Function.iterate_succ_apply', axisAvg]
    have he : (∫ t in -r..r, ((axisAvg r i)^[q] F) (x + Pi.single i t)) =
        ∫ _t in -r..r, c := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -r ≤ r)] at ht
      apply ih
      intro u hu
      have hsum : (Pi.single i t : Fin d → ℝ) + Pi.single i u = Pi.single i (t + u) := by
        ext j
        by_cases hj : j = i <;> simp [hj]
      rw [add_assoc, hsum]
      apply hf
      push_cast
      linarith [abs_add_le t u, (abs_le.mpr ht : |t| ≤ r)]
    rw [he, intervalIntegral.integral_const, smul_smul,
      show r - -r = 2 * r by ring, inv_mul_cancel₀ (by positivity), one_smul]

theorem axesAvg_const_nodup (hr : 0 < r) (q : ℕ) (l : List (Fin d))
    (hl : l.Nodup) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (c : ℂ)
    (hf : ∀ y : Fin d → ℝ, (∀ i, |y i - x i| ≤ (q : ℝ) * r) →
      (∀ i, i ∉ l → y i = x i) → F y = c) : axesAvg r q l F x = c := by
  induction l generalizing x with
  | nil => exact hf x (by intro i; simp; positivity) (fun _ _ => rfl)
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    change ((axisAvg r i)^[q] (axesAvg r q l F)) x = c
    apply axisIter_const hr
    intro t ht
    apply ih hl'
    intro y hy eq
    apply hf y
    · intro j
      by_cases h : j = i
      · subst j
        rw [eq i hi]
        simpa using ht
      · simpa [h] using hy j
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      simpa [hj.1] using eq j hj.2

theorem axesAvg_const_box (hr : 0 < r) (q : ℕ) (F : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) (c : ℂ)
    (hf : ∀ y : Fin d → ℝ, (∀ i, |y i - x i| ≤ (q : ℝ) * r) → F y = c) :
    axesAvg r q (List.finRange d) F x = c :=
  axesAvg_const_nodup hr q _ (List.nodup_finRange d) F x c (fun y hy _ => hf y hy)

theorem axisIter_norm_le_one (hr : 0 < r) (i : Fin d) (q : ℕ)
    (F : (Fin d → ℝ) → ℂ) (hf : ∀ y, ‖F y‖ ≤ 1) (x : Fin d → ℝ) :
    ‖((axisAvg r i)^[q] F) x‖ ≤ 1 := by
  induction q generalizing x with
  | zero => exact hf x
  | succ q ih =>
    rw [Function.iterate_succ_apply', axisAvg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (2 * r)⁻¹)]
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2 * r)).mpr
    calc
      _ ≤ 1 * |r - -r| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ih (x + Pi.single i t))
      _ = 2 * r * 1 := by rw [abs_of_pos (by linarith : 0 < r - -r)]; ring

theorem axesAvg_norm_le_one (hr : 0 < r) (q : ℕ) (l : List (Fin d))
    (F : (Fin d → ℝ) → ℂ) (hf : ∀ y, ‖F y‖ ≤ 1) (x : Fin d → ℝ) :
    ‖axesAvg r q l F x‖ ≤ 1 := by
  induction l generalizing x with
  | nil => exact hf x
  | cons i l ih => exact axisIter_norm_le_one hr i q (axesAvg r q l F) ih x

end
end Q484.FourierCut

