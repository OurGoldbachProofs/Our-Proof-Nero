import SymStationaryPnt
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime
theorem empirical_mean :
    Tendsto (fun N : ℕ => ∫ ω, ω 1 ∂(empirical N : Measure Ω)) atTop (𝓝 (1:ℝ)) := by
  have A := prime_asymptotic.comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have B := tendsto_const_nhds (x := Real.log 2) |>.div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have D := (A.mul ((tendsto_const_nhds (x := (2:ℝ))).mul (B.add_const 1))).sub prime_asymptotic
  norm_num [Function.comp_def] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [empirical_integral (by omega)]
  have eq (k : ℕ) : sample n k 1 = ((p (k+1) : ℝ) - p k) / Real.log n := by
    unfold sample
    rw [show ((k:ℤ)+1).toNat = k+1 by omega]
  simp_rw [eq, ← Finset.sum_div]
  rw [Finset.sum_Ico_sub (fun i => (p i:ℝ)) (by omega)]
  have h : (1:ℝ)<n := by exact_mod_cast hn
  have hp := Real.log_pos h
  have hh := Real.log_pos (show 1 < 2*(n:ℝ) by linarith)
  have he := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)
  rw [he] at hh ⊢
  field_simp


theorem stationary_mean {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ)) :
    (∫ ω, ω 1 ∂(μ : Measure Ω)) ≤ (1:ℝ) := by
  have nonneg {N : ℕ} (h : 0 < N) : ∀ᵐ ω ∂(empirical N : Measure Ω), 0 ≤ ω 1 := by
    rw [ae_iff]
    have ms : MeasurableSet {ω : Ω | ¬ 0 ≤ ω 1} := by
      simp only [not_le]
      exact measurableSet_lt (measurable_pi_apply _) measurable_const
    rw [empirical_eq h,sampleMeasure,Measure.smul_apply, Measure.finsetSum_apply]
    suffices ∀ k : ℕ, 0 ≤ sample N k 1 by
      simp [Measure.dirac_apply' _ ms,Set.indicator,this]
    intro k
    unfold sample p
    apply div_nonneg _ (Real.log_nonneg (by exact_mod_cast h))
    exact sub_nonneg.mpr (Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)))
  have l := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure Ω)) (μs := fun n => (empirical (φ n) : Measure Ω))
    (f := fun ω => max (ω 1) 0) ((continuous_apply 1).max continuous_const) (fun ω => le_max_right _ _)
    (fun _ op => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ op)
  have d := ENNReal.tendsto_ofReal ((empirical_mean.comp hφ))
  have e : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (max (ω 1) 0) ∂(empirical (φ n) : Measure Ω))
      atTop (𝓝 (ENNReal.ofReal 1)) := by
    apply d.congr'
    filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
    rw [Function.comp_apply,integral_eq_lintegral_of_nonneg_ae (nonneg hn) (measurable_pi_apply _).aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    · apply lintegral_congr_ae
      filter_upwards [nonneg hn] with ω hw using by rw [max_eq_left hw]
    · obtain ⟨C,hC,bd⟩ := empirical_moment 1
      exact ne_of_lt (lt_of_le_of_lt (le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_abs_self _)) (bd _)) (lt_top_iff_ne_top.mpr hC))
  have hnon : ∀ᵐ ω ∂(μ : Measure Ω), 0 ≤ ω 1 := by
    filter_upwards [support_limit hφ hμ] with ω hw using hw.1 ▸ hw.2 zero_le_one
  rw [integral_eq_lintegral_of_nonneg_ae hnon (measurable_pi_apply _).aestronglyMeasurable]
  have b := l.trans e.liminf_eq.le
  simpa using ENNReal.toReal_mono (ENNReal.ofReal_ne_top) ((lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans b)
#print axioms empirical_mean
#print axioms stationary_mean
end SymPrime
