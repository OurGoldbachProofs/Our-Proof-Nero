import SymBase
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace SymPrime
theorem stationary_subseq (ν : ℕ → ProbabilityMeasure Ω)
    (h : ∀ j : ℤ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, (∫⁻ ω, ENNReal.ofReal |ω j| ∂(ν n : Measure Ω)) ≤ C) :
    ∃ μ : ProbabilityMeasure Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  have hc : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℤ
    choose C hf hb using h
    let r : ℤ → ℝ≥0∞ := fun j => C j / δ j + 1
    have rf (j) : r j ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.div_ne_top (hf j) (by exact_mod_cast (hd j).ne'), ENNReal.one_ne_top⟩
    have rp (j) : r j ≠ 0 := by simp [r]
    refine ⟨Set.pi univ (fun j => Icc (-(r j).toReal) (r j).toReal),
      isCompact_univ_pi (fun _ => isCompact_Icc), ?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    let bad := fun j : ℤ => {ω : Ω | r j ≤ ENNReal.ofReal |ω j|}
    refine le_trans (measure_mono (t := ⋃ j, bad j) ?_) ((measure_iUnion_le _).trans
      ((tsum_le_tsum ?_).trans hs.le))
    · intro ω hω
      by_contra hn
      apply hω
      intro j _
      apply abs_le.mp
      have le : ENNReal.ofReal |ω j| ≤ r j := le_of_not_ge fun g => hn (mem_iUnion.mpr ⟨j,g⟩)
      exact (ENNReal.ofReal_le_iff_le_toReal (rf j)).mp le
    · intro j
      refine (meas_ge_le_lintegral_div (f := fun ω : Ω => ENNReal.ofReal |ω j|)
        ((measurable_pi_apply j).abs.ennreal_ofReal.aemeasurable) (rp j) (rf j)).trans ?_
      apply (ENNReal.div_le_iff (rp j) (rf j)).mpr
      refine (hb j n).trans ?_
      rw [mul_comm]
      apply (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr (hd j).ne') ENNReal.coe_ne_top).mp
      exact self_le_add_right _ _
  obtain ⟨μ,_,φ,hφ,lim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self (f := ν) n))
  exact ⟨μ,φ,hφ,lim⟩

theorem stationary_integrable {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (lim : Tendsto ν atTop (𝓝 μ))
    (h : ∀ j : ℤ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, (∫⁻ ω, ENNReal.ofReal |ω j| ∂(ν n : Measure Ω)) ≤ C)
    (j : ℤ) : Integrable (fun ω : Ω => ω j) (μ : Measure Ω) := by
  obtain ⟨C,hc,hb⟩ := h j
  refine ⟨(measurable_pi_apply j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  have l := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure Ω)) (μs := fun n => (ν n : Measure Ω))
    (f := fun ω => |ω j|) (continuous_apply j).abs (fun ω => abs_nonneg _)
    (fun _ op => ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim op)
  exact lt_of_le_of_lt (l.trans (liminf_le_of_le (by isBoundedDefault) (fun b h => let ⟨n,hn⟩ := h.exists; hn.trans (hb n)))) (lt_top_iff_ne_top.mpr hc)
#print axioms stationary_subseq
#print axioms stationary_integrable
end SymPrime
