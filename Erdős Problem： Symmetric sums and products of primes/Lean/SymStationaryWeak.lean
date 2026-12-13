import SymStationary
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime

theorem finite_weak_bound {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ))
    {ι : Type} (S : Finset ι) (U : ι → Set Ω) (op : ∀ i, IsOpen (U i)) {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Ico N (2*N), ((S.filter (fun i => sample N k ∈ U i)).card : ℝ) ≤ (N:ℝ)*C) :
    ∑ i ∈ S, (μ : Measure Ω).real (U i) ≤ C := by
  have lower (ε : ℝ) (he : 0 < ε) (i : ι) :
      ∀ᶠ n : ℕ in atTop, (μ : Measure Ω).real (U i) - ε ≤
        (empirical (φ n) : Measure Ω).real (U i) := by
    by_cases h : (μ : Measure Ω).real (U i) - ε ≤ 0
    · exact Eventually.of_forall fun _ => h.trans measureReal_nonneg
    have lt := (ENNReal.ofReal_lt_ofReal_iff (by linarith :
        0 < (μ : Measure Ω).real (U i))).mpr (sub_lt_self _ he)
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at lt
    filter_upwards [eventually_lt_of_lt_liminf
      (lt_of_lt_of_le lt (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (op i)))] with n hn
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hn.le
  have ev (ε : ℝ) (he : 0 < ε) : (∑ i ∈ S, (μ : Measure Ω).real (U i)) - S.card * ε ≤ C := by
    obtain ⟨n,ls,ht,hp⟩ := (((eventually_all_finset S).mpr (fun i _ => lower ε he i)).and
      (hφ.eventually (hb.and (eventually_gt_atTop 0)))).exists
    have hh := Finset.sum_le_sum ls
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hh
    apply hh.trans
    simp_rw [fun i => empirical_apply hp (op i).measurableSet, ← Finset.sum_div]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm C]
    simp_rw [← Finset.sum_boole] at ht ⊢
    rwa [Finset.sum_comm]
  have t : Tendsto (fun ε : ℝ => (∑ i ∈ S, (μ : Measure Ω).real (U i)) - S.card * ε)
      (𝓝[>] 0) (𝓝 (∑ i ∈ S, (μ : Measure Ω).real (U i))) := by
    have c : Continuous (fun ε : ℝ => (∑ i ∈ S, (μ : Measure Ω).real (U i)) - S.card * ε) := by fun_prop
    simpa only [mul_zero,sub_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  exact le_of_tendsto t (eventually_mem_nhdsWithin.mono ev)
end SymPrime
