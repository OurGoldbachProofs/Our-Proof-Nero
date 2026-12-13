import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SymPrime

variable {X : Type*} [m : MeasurableSpace X] {T : X → X} {ν : Measure X}

private theorem limit_measure [IsFiniteMeasure ν] (hp : MeasurePreserving T ν ν)
    {s : Set X} (hs : MeasurableSet s) {u : ℕ → ℕ} {c : ℝ}
    (hu : Tendsto u atTop atTop)
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => birkhoffAverage ℝ T (s.indicator (fun _ => (1 : ℝ))) (u n) x) atTop (𝓝 c)) :
    (ν s).toReal = (ν univ).toReal * c := by
  classical
  let f := s.indicator (fun _ => (1 : ℝ))
  have mf : Measurable f := measurable_const.indicator hs
  have bd (x : X) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  have conv : Tendsto (fun n => ∫ x, birkhoffAverage ℝ T f (u n) x ∂ν) atTop
      (𝓝 (∫ _ : X, c ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      change AEStronglyMeasurable (fun x => (↑(u n) : ℝ)⁻¹ * ∑ i ∈ Finset.range (u n), f (T^[i] x)) ν
      exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
        mf.comp (hp.measurable.iterate i))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine Eventually.of_forall fun x => ?_
      simp only [birkhoffAverage,birkhoffSum,norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      by_cases hn : u n = 0
      · simp [hn]
      apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < u n)).mpr
      rw [← Real.norm_eq_abs]
      apply (norm_sum_le _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.range (u n)) (fun i _ => bd (T^[i] x))
    · exact h
  have const : Tendsto (fun n => ∫ x, birkhoffAverage ℝ T f (u n) x ∂ν) atTop (𝓝 (ν s).toReal) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    simp only [birkhoffAverage,birkhoffSum,smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (show Integrable (fun x => f (T^[i] x)) ν from
        (integrable_const (1 : ℝ)).mono' (mf.comp (hp.measurable.iterate i)).aestronglyMeasurable (Eventually.of_forall fun x => bd (T^[i] x))))]
    have val (i : ℕ) : (∫ x, f (T^[i] x) ∂ν) = (ν s).toReal := by
      rw [← integral_map (hp.iterate i).measurable.aemeasurable mf.aestronglyMeasurable,
        (hp.iterate i).map_eq]
      exact integral_indicator_one hs
    simp_rw [val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by positivity)]
  simpa [integral_const,Measure.real] using tendsto_nhds_unique const conv

theorem ergodic_of_pi_average [IsProbabilityMeasure ν] (hp : MeasurePreserving T ν ν)
    {C : Set (Set X)} (gen : m = MeasurableSpace.generateFrom C) (pi : IsPiSystem C)
    (h : ∀ s ∈ C, ∃ (c : ℝ) (u : ℕ → ℕ), Tendsto u atTop atTop ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => birkhoffAverage ℝ T (s.indicator (fun _ => (1 : ℝ))) (u n) x) atTop (𝓝 c)) :
    Ergodic T ν := by
  apply Ergodic.of_preimage_eq hp
  intro A ha eq
  have hr := hp.restrict_preimage ha
  rw [eq] at hr
  have indep : ν.restrict A = ν A • ν := by
    apply ext_of_generate_finite C gen pi
    · intro s hs
      have ms : MeasurableSet s := by
        exact (show MeasurableSpace.generateFrom C ≤ m from gen.ge) _ (MeasurableSpace.measurableSet_generateFrom hs)
      obtain ⟨c,u,hu,hc⟩ := h s hs
      have val := limit_measure hp ms hu hc
      simp only [measure_univ, ENNReal.toReal_one, one_mul] at val
      have cut := limit_measure hr ms hu (ae_restrict_of_ae hc)
      change ν.restrict A s = ν A * ν s
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
      simpa [ENNReal.toReal_mul,val] using cut
    · simp
  have z := congrArg (fun μ : Measure X => μ Aᶜ) indep
  simp [Measure.restrict_apply ha.compl] at z
  rw [eventuallyEmptyOrUniv_iff]
  rcases z with h|h
  · right; rw [ae_iff]; simpa using h
  · left; rw [ae_iff]; exact h

#print axioms ergodic_of_pi_average
end SymPrime
