import LebFarMassRows
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb
set_option maxHeartbeats 900000 in
theorem far_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 1/(n:ℝ) ≤ d →
    ∀ L : ℝ → ℝ → ℝ, Continuous (Function.uncurry L) → (∀ t s, L t s ≤ 2*K d t s) →
    (∫ t in (-π)..π, ∫ s in (-π)..π, L t s) ≤ C*(Real.log n)^2 ∧
    ∀ t, (∫ s in (-π)..π, L t s * w s) ≤ C*Real.log n := by
  refine ⟨128*π^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 5] with n hn
  intro d hd L cL hL
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have dp := lt_of_lt_of_le (show 0 < 1/(n:ℝ) by positivity) hd
  have pp : -π ≤ π := by linarith [Real.pi_pos]
  have cw : Continuous w := by unfold w; fun_prop
  have cs (t : ℝ) : Continuous (L t) := cL.comp (continuous_const.prodMk continuous_id)
  have int (t : ℝ) : (∫ s in (-π)..π, 4 * sumA d t s) ≤ 32 * π * Real.log n := by
    rw [intervalIntegral.integral_const_mul]
    linarith [sumA_log n hn d hd t]
  have u (t : ℝ) : Continuous (fun s => 4 * sumA d t s) := continuous_const.mul (sumA_cont dp t)
  constructor
  · have ci : Continuous (fun t => ∫ s in (-π)..π, L t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cL _ _
    have cp : Continuous (fun t => 1/(w t+d)) := by
      apply Continuous.div (f := fun _ : ℝ => (1:ℝ)) (g := fun t => w t + d)
        continuous_const (cw.add continuous_const)
      intro t; exact (add_pos_of_nonneg_of_pos (abs_nonneg _) dp).ne'
    calc
      _ ≤ ∫ t in (-π)..π, (32 * π * Real.log n) * (1/(w t+d)) := by
        apply intervalIntegral.integral_mono pp (ci.intervalIntegrable _ _)
          ((continuous_const.mul cp).intervalIntegrable _ _)
        intro t
        simp only [Pi.mul_apply,← mul_div_assoc,mul_one]
        have hp : 0 < w t + d := add_pos_of_nonneg_of_pos (abs_nonneg _) dp
        apply (le_div_iff₀ hp).mpr
        rw [← intervalIntegral.integral_mul_const]
        apply le_trans _ (int t)
        exact intervalIntegral.integral_mono pp (((cs t).mul continuous_const).intervalIntegrable _ _)
          ((u t).intervalIntegrable _ _) (fun s =>
            (mul_le_mul_of_nonneg_right (hL t s) hp.le).trans (sumA_major dp t s).1)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        have ln := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
        exact (mul_le_mul_of_nonneg_left (invW_log n hn d hd)
          (show 0 ≤ 32 * π * Real.log n by positivity)).trans_eq (by ring)
  · intro t
    have ln := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
    apply le_trans _ ((int t).trans (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) ln))
    exact intervalIntegral.integral_mono pp (((cs t).mul cw).intervalIntegrable _ _)
      ((u t).intervalIntegrable _ _) (fun s =>
        (mul_le_mul_of_nonneg_right (hL t s) (abs_nonneg _)).trans (sumA_major dp t s).2)
#print axioms far_mass
end Leb
