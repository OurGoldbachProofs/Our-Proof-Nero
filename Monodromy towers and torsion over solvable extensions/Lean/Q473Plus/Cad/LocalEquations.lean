import Q473Plus.Cad.DiscBox
import Q473Plus.Cad.PowerSlices

open Set Filter Topology
open scoped NNReal ENNReal

namespace Q473Plus.Cad

variable {k A : Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [MeasurableSpace k] [BorelSpace k] [SecondCountableTopology k]
  [NormedAddCommGroup A] [NormedSpace k A] [FiniteDimensional k A]

theorem local_equations {n : ℕ} (Z : Set (Fin n → k)) (z : Fin n → k)
    (F : (Fin n → k) → A) (ha : AnalyticAt k F z)
    (he : ∀ᶠ x in 𝓝 z, x ∈ Z ↔ F x = 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      (∀ l : A →L[k] k, discSlices (Metric.eball (0 : k) δ) n (fun t => l (F (z+t)))) ∧
      (∀ l : A →L[k] k, MeasurableSet (polyBox (Metric.eball (0 : k) δ) n ∩
        {t | l (F (z+t)) = 0})) ∧
      ∀ t ∈ polyBox (Metric.eball (0 : k) δ) n,
        (z+t ∈ Z ↔ ∀ l : A →L[k] k, l (F (z+t)) = 0) := by
  obtain ⟨p, r, hp⟩ := ha
  have hs := hp.comp_sub (-z)
  simp only [add_neg_cancel, sub_neg_eq_add] at hs
  have hh : HasFPowerSeriesOnBall (fun t => F (z+t)) p 0 r := by
    simpa only [add_comm z] using hs
  have ht : Tendsto (fun t => z+t) (𝓝 0) (𝓝 z) := by
    simpa [Pi.add_def] using! (continuous_const.add continuous_id :
      Continuous (fun t => z+t)).tendsto 0
  obtain ⟨s, hpos, hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually he)
  have hu : Tendsto (fun d : ℝ≥0 => (d : ℝ≥0∞) + d + d) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun d : ℝ≥0 => (d : ℝ≥0∞) + d + d) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hv : Tendsto (fun d : ℝ≥0 => (d : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (NNReal.continuous_coe.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hi : ∀ᶠ d : ℝ≥0 in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hr, hlt⟩ := (hi.and
    ((hu.eventually (gt_mem_nhds hp.r_pos)).and (hv.eventually (gt_mem_nhds hpos)))).exists
  have hd : 0 < δ := hδ
  refine ⟨δ, hd, fun l => power_slices (l.comp_hasFPowerSeriesOnBall hh) δ hd hr, ?_, ?_⟩
  · intro l
    rw [box_eball n δ hd]
    apply zero_on_open_measurable Metric.isOpen_eball
    exact (l.comp_hasFPowerSeriesOnBall hh).continuousOn.mono
      (Metric.eball_subset_eball (le_trans (le_add_left le_rfl) (le_of_lt hr)))
  · intro t ht'
    rw [box_eball n δ hd, Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero,
      eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at ht'
    have hm : t ∈ Metric.ball 0 s := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_trans (show ‖t‖ < (δ : ℝ) from ht') hlt
    have hj : z+t ∈ Z ↔ F (z+t) = 0 := hsub hm
    rw [hj]
    constructor
    · intro h l
      rw [h, map_zero]
    · intro h
      by_contra hne
      obtain ⟨l, hl, _⟩ := Submodule.exists_le_ker_of_notMem
        (show F (z+t) ∉ (⊥ : Submodule k A) from hne)
      exact hl (h l.toContinuousLinearMap)

end Q473Plus.Cad
