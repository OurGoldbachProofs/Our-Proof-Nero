import Mathlib
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace Sym.Average
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
  (a : K) (hd : DenseRange (fun n : ℤ => n • a))

include hd in
theorem rotation_average (f : K → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (n • a))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let T : K → K := fun x => a+x
  have ht : Continuous T := continuous_const.add continuous_id
  let u := fun n => (empiricalMeasure T 0 n).toProbabilityMeasure
  have lim : Tendsto u atTop (𝓝 μ.toProbabilityMeasure) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro ν hν
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have inv : ∀ z : K, (∫ x, g (z+x) ∂(ν : Measure K)) = ∫ x, g x ∂(ν : Measure K) := by
      have step : ∀ z : K, (∫ x, g (z+a+x) ∂(ν : Measure K)) = ∫ x, g (z+x) ∂(ν : Measure K) := by
        intro z
        let b : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun x => g (z+x), by fun_prop⟩
        simp_rw [add_assoc]
        refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt ht hν (g := b) ?_
        apply tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder T 0 b
        exact b.isBounded_range.subset (Set.range_comp_subset_range ..)
      have cont : Continuous (fun z : K => ∫ x, g (z+x) ∂(ν : Measure K)) := by
        apply continuous_iff_continuousAt.mpr
        intro z
        apply tendsto_integral_filter_of_dominated_convergence
          (fun _ => ‖g.toBoundedContinuousFunction‖)
        · exact Eventually.of_forall fun w => (show Continuous (fun x => g (w+x)) by fun_prop).aestronglyMeasurable
        · exact Eventually.of_forall fun w => Eventually.of_forall fun x => g.toBoundedContinuousFunction.norm_coe_le_norm _
        · exact integrable_const _
        · exact Eventually.of_forall fun x => (show Continuous (fun w => g (w+x)) by fun_prop).tendsto _
      intro z
      refine hd.induction_on (p := fun w => (∫ x, g (w+x) ∂(ν : Measure K)) = ∫ x, g x ∂(ν : Measure K)) z (isClosed_eq cont continuous_const) ?_
      · intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => simp only [add_zsmul,one_zsmul]; exact (step _).trans ih
        | pred n ih =>
          simp only [sub_zsmul,one_zsmul]
          have hr := step ((-(n : ℤ)) • a - a)
          rw [sub_add_cancel] at hr
          simpa only [sub_eq_add_neg] using hr.symm.trans ih
    have sw := integral_integral_swap (μ := μ) (ν := (ν : Measure K))
      (f := fun z x => g (z+x))
      ((show Continuous (fun p : K × K => g (p.1+p.2)) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    simp_rw [inv, integral_add_right_eq_self] at sw
    simpa using sw
  let b : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim b
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (fun n => ∫ x, f x ∂empiricalMeasure T 0 n) atTop (𝓝 (∫ x, f x ∂μ)) at l
  have t : ∀ n : ℕ, T^[n] 0 = n • a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,succ_nsmul]; exact add_comm _ _
  simp only [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)] at l
  simpa only [birkhoffAverage, birkhoffSum, t, smul_eq_mul] using l
#print axioms rotation_average
end Sym.Average
