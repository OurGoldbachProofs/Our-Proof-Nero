import Mathlib
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymReturns
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem no_decay (V : ℕ → Set Ω) (q : ℕ)
    (mv : ∀ n, MeasurableSet (V n))
    {b : ℝ≥0∞} (hb : 0 < b)
    (lower : ∀ᶠ n in atTop, ∃ T : ℕ → Ω → Ω,
      (∀ j, MeasurePreserving (T j) μ μ) ∧ b ≤ μ (⋃ j ∈ Finset.range q, T j ⁻¹' V n)) :
    ¬ Tendsto (fun n => μ (V n)) atTop (𝓝 0) := by
  intro h
  have ht : Tendsto (fun n => (q : ℝ≥0∞) * μ (V n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (by simp : (q : ℝ≥0∞) ≠ ∞))
  obtain ⟨n, ⟨T, hp, hn⟩, lt⟩ := (lower.and (ht.eventually (gt_mem_nhds hb))).exists
  apply lt.not_ge
  refine hn.trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp [fun j => (hp j).measure_preimage (mv n).nullMeasurableSet]
#print axioms no_decay
end SymReturns
