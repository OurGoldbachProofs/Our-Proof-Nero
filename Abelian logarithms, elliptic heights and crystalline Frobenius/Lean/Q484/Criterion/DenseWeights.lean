import Mathlib

namespace Q484.Criterion

/-- Choose global coefficients approximating the local weights coordinate by
coordinate. The tolerances need no common positive lower bound. -/
theorem exists_dense_weights {K L ι : Type*} [Field K] [NormedField L]
    (σ : K →+* L) (hσ : DenseRange σ) (x : ι → L) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) :
    ∃ c : ι → K, ∀ i, ‖σ (c i) - x i‖ < ε i := by
  have h : ∀ i : ι, ∃ a : K, ‖σ a - x i‖ < ε i := by
    intro i
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hσ (x i)) (ε i) (hε i)
    exact ⟨a, by rwa [← dist_eq_norm, dist_comm]⟩
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-- The canonical map to the completion at a chosen norm has dense image. -/
theorem completion_dense_range (K : Type*) [NormedField K] :
    DenseRange (fun a : K => (a : UniformSpace.Completion K)) :=
  UniformSpace.Completion.denseRange_coe

end Q484.Criterion
