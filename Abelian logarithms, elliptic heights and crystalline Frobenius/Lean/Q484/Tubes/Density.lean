import Mathlib

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- Quantitative comparison on a compact coordinate box when the coordinate
pushforward is represented by the continuous inverse Jacobian. -/
lemma compact_density {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [TopologicalSpace Z] (μ : Measure Y) (ν : Measure Z) (domain : Set Y)
    (coord : Y → Z) (K : Set Z) (hK : MeasurableSet K) (hc : IsCompact K) (hne : K.Nonempty)
    (J : Z → ℝ) (hj : ContinuousOn J K)
    (change : (μ.restrict domain).map coord =
      (ν.restrict K).withDensity (fun z => ENNReal.ofReal (J z))) :
    ∃ C : ℝ, 0 ≤ C ∧ (μ.restrict domain).map coord ≤ ENNReal.ofReal C • ν := by
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne hj
  refine ⟨max 0 (J z), le_max_left _ _, ?_⟩
  rw [change]
  apply Measure.le_iff.mpr
  intro s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs, smul_apply, smul_eq_mul]
  calc
    _ ≤ ∫⁻ _ in s ∩ K, ENNReal.ofReal (max 0 (J z)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hs.inter hK)] with x hx
      exact ENNReal.ofReal_le_ofReal ((hmax hx.2).trans (le_max_right _ _))
    _ ≤ _ := by
      rw [setLIntegral_const]
      grw [measure_mono (Set.inter_subset_left : s ∩ K ⊆ s)]

end Q484.Tubes


