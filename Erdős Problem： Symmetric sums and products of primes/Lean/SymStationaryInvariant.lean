import SymStationarySample
open MeasureTheory Filter Topology
namespace SymPrime

theorem sample_shift_one (N k : ℕ) :
    shift 1 (sample N k) = sample N (k+1) := by
  ext j
  simp only [shift,sample,add_zero,Int.toNat_natCast]
  have a : ((k : ℤ) + 1).toNat = k+1 := by omega
  have b : (k : ℤ) + (j+1) = ((k+1 : ℕ) : ℤ) + j := by omega
  rw [a,b]
  ring

private theorem shifted_integral (f : BoundedContinuousFunction Ω ℝ) {N : ℕ} (hN : 0 < N) :
    (∫ ω, f (shift 1 ω) ∂(empirical N : Measure Ω)) -
      (∫ ω, f ω ∂(empirical N : Measure Ω)) =
    (N:ℝ)⁻¹ * (f (sample N (2*N)) - f (sample N N)) := by
  rw [empirical_integral hN, empirical_integral hN, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [sample_shift_one]
  congr 1
  exact Finset.sum_Ico_sub (fun k => f (sample N k)) (by omega)

theorem stationary_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ)) :
    MeasurePreserving (shift 1) (μ : Measure Ω) (μ : Measure Ω) := by
  refine ⟨(continuous_shift 1).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (continuous_shift 1).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let g := f.compContinuous ⟨shift 1, continuous_shift 1⟩
  have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  have diff := (conv g).sub (conv f)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique diff
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
    ((tendsto_const_nhds (x := ‖f‖+‖f‖)).div_atTop (tendsto_natCast_atTop_atTop.comp hφ))
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
  change |(∫ ω, f (shift 1 ω) ∂(empirical (φ n) : Measure Ω)) -
      (∫ ω, f ω ∂(empirical (φ n) : Measure Ω))| ≤ (‖f‖+‖f‖) / (φ n : ℝ)
  rw [shifted_integral f hn, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (φ n : ℝ)⁻¹), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

theorem stationary_all {μ : Measure Ω} (h : MeasurePreserving (shift 1) μ μ)
    (n : ℤ) : MeasurePreserving (shift n) μ μ := by
  have pos : ∀ k : ℕ, MeasurePreserving (shift k) μ μ := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, show shift 0 = id from funext shift_zero]
      exact MeasurePreserving.id μ
    | succ k ih =>
      rw [Nat.cast_succ, show shift ((k : ℤ)+1) = shift k ∘ shift 1 by
        ext ω : 1
        exact (shift_comp _ _ ω).symm]
      exact ih.comp h
  by_cases hn : 0 ≤ n
  · simpa [Int.toNat_of_nonneg hn] using pos n.toNat
  have hp : MeasurePreserving (shift (-n)) μ μ := by
    simpa [Int.toNat_of_nonneg (show 0 ≤ -n by omega)] using pos (-n).toNat
  refine ⟨(continuous_shift n).measurable, ?_⟩
  calc
    Measure.map (shift n) μ = Measure.map (shift n) (Measure.map (shift (-n)) μ) := by rw [hp.map_eq]
    _ = μ := by
      rw [Measure.map_map (continuous_shift n).measurable hp.measurable,
          show shift n ∘ shift (-n) = id by
            funext ω
            simp [Function.comp_apply,shift_comp,shift_zero],Measure.map_id]

#print axioms stationary_all
#print axioms stationary_limit
end SymPrime
