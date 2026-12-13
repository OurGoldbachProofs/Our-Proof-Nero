import LebNearOscSum

open Real MeasureTheory Filter
open scoped Real Interval
noncomputable section
namespace Leb
open Osc

theorem oscillatory_integrable {d L : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (zero : f 0 = 0)
    (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (n : ℕ) :
    IntervalIntegrable (fun t => g d (a t) / a t *
      (Real.sign (Real.sin (n*t)) * Real.cos (n*t) * f t)) volume (-π) π :=
  signal_int hd hL zero lip n

theorem oscillatory_error (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d → ∀ f : ℝ → ℝ, f 0=0 →
      (∀ s t, |f s - f t| ≤ B * Real.log n * |s-t|) →
      (∫ t in (-π)..π, g d (a t) / a t *
        (Real.sign (Real.sin (n*t)) * Real.cos (n*t) * f t)) ≤ C * rate n := by
  refine ⟨12*π^2*B,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn hl
  change 1 ≤ Real.log n at hl
  have hL : 0 ≤ B * log n := mul_nonneg hB.le (by linarith)
  intro d hd f hz lip
  have hi := signal_int hd hL hz lip n
  have pos := pi_pos
  have negint : IntervalIntegrable (signal d n f) volume (-π) 0 := by
    apply hi.mono_set
    rw [Set.uIcc_of_le (by linarith : -π ≤ 0), Set.uIcc_of_le (by linarith : -π ≤ π)]
    exact Set.Icc_subset_Icc le_rfl pos.le
  have posint : IntervalIntegrable (signal d n f) volume 0 π := by
    apply hi.mono_set
    rw [Set.uIcc_of_le pos.le,Set.uIcc_of_le (by linarith : -π ≤ π)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have refl : (∫ t in (-π)..0, signal d n f t) =
      ∫ t in (0:ℝ)..π, signal d n (fun x => - f (-x)) t := by
    have e := intervalIntegral.integral_comp_neg (a:=0) (b:=π) (signal d n f)
    rw [neg_zero] at e
    rw [← e]
    apply intervalIntegral.integral_congr
    intro t _
    simp [signal, wave, wt_even, Real.sign_neg]
  have flip : ∀ s t, |-f (-s) - -f (-t)| ≤ B * log n * |s-t| := by
    intro s t
    simpa only [neg_sub_neg,abs_sub_comm t s] using lip (-t) (-s)
  have left := half_bound hd hL (f:=fun t => -f (-t)) (by simp [hz]) flip hn
  rw [← refl] at left
  have right := half_bound hd hL hz lip hn
  change (∫ t in (-π)..π, signal d n f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals negint posint]
  apply (add_le_add (le_of_abs_le left) (le_of_abs_le right)).trans
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold rate
  have lp : 0 < log n := by linarith
  field_simp
  nlinarith

#print axioms oscillatory_error
end Leb

