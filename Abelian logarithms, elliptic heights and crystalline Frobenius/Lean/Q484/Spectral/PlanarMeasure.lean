import Mathlib

namespace Q484.Spectral
open MeasureTheory Real
open scoped ENNReal
noncomputable section

def directionBranch (b : Bool) : Measure (Bool × ℝ) :=
  (volume.restrict (Set.Ioc 0 π)).map (fun θ : ℝ => (b,θ))

def directionMeasure : Measure (Bool × ℝ) :=
  (2:ℝ≥0∞)⁻¹ • (directionBranch true + directionBranch false)

instance directionBranch_finite (b : Bool) : IsFiniteMeasure (directionBranch b) := by
  unfold directionBranch
  infer_instance

instance directionMeasure_finite : IsFiniteMeasure directionMeasure := by
  unfold directionMeasure
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

private theorem directionEmbedding (b : Bool) :
    MeasurableEmbedding (fun θ : ℝ => (b,θ)) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, by fun_prop, ?_⟩
  intro s hs
  rw [show (fun θ : ℝ => (b,θ)) '' s = ({b} : Set Bool) ×ˢ s by
    ext ⟨a,t⟩; simp [eq_comm, and_comm]]
  exact (measurableSet_singleton b).prod hs

theorem directionFlip_preserving :
    MeasurePreserving (fun d : Bool × ℝ => (!d.1,d.2)) directionMeasure directionMeasure := by
  have hm : Measurable (fun d : Bool × ℝ => (!d.1,d.2)) :=
    ((measurable_of_finite (fun b : Bool => !b)).comp measurable_fst).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  unfold directionMeasure directionBranch
  rw [Measure.map_smul, Measure.map_add _ _ hm,
    Measure.map_map hm (directionEmbedding true).measurable,
    Measure.map_map hm (directionEmbedding false).measurable, add_comm]
  rfl
  exact hm.aemeasurable

variable (f : Bool × ℝ → ℝ)
    (h : ∀ b, ContinuousOn (fun θ => f (b,θ)) (Set.Icc 0 π))

include h in
theorem directionBranchIntegrable (b : Bool) : Integrable f (directionBranch b) := by
  unfold directionBranch
  rw [(directionEmbedding b).integrable_map_iff]
  exact (h b).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

include h in
theorem directionIntegrable : Integrable f directionMeasure := by
  exact ((directionBranchIntegrable f h true).add_measure
    (directionBranchIntegrable f h false)).smul_measure (by simp)

include h in
theorem directionIntegral :
    (∫ d, f d ∂directionMeasure) =
      (∫ θ in (0:ℝ)..π, f (true,θ) + f (false,θ)) / 2 := by
  have hi (b : Bool) : IntegrableOn (fun θ => f (b,θ)) (Set.Ioc 0 π) volume :=
    (h b).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  unfold directionMeasure
  rw [integral_smul_measure, integral_add_measure (directionBranchIntegrable f h true)
    (directionBranchIntegrable f h false), intervalIntegral.integral_of_le pi_pos.le,
    integral_add (hi true) (hi false)]
  unfold directionBranch
  rw [(directionEmbedding true).integral_map, (directionEmbedding false).integral_map]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

end
end Q484.Spectral
