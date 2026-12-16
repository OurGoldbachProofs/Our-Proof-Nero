import Q473Plus.Cad.FixedSheets
import Q473Plus.Volume.Sheets

open MeasureTheory Filter Set Topology

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The real ratios used by the volume estimates, for the natural
permutation representation on cosets. -/
theorem volume_sheet_limit (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (hm : Antitone T)
    (γ : G) (a : ℕ) :
    Tendsto (fun j => ((Q473Plus.Volume.fixedSheets
      (MulAction.toPermHom G (G ⧸ T j) γ) a).card : ℝ) / Fintype.card (G ⧸ T j))
      atTop (𝓝 (μ (conjugacyEvent (γ ^ a) (⋂ j, (T j : Set G)))).toReal) := by
  classical
  let F (j : ℕ) := Q473Plus.Volume.fixedSheets (MulAction.toPermHom G (G ⧸ T j) γ) a
  have hf : ∀ j q, q ∈ F j ↔ γ ^ a • q = q := by
    intro j q
    simp only [F, Q473Plus.Volume.fixedSheets, Finset.mem_filter, Finset.mem_univ,
      true_and, ← map_pow]
    rfl
  have h := fixed_sheet_limit μ hi T hc hm (γ ^ a) F hf
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_natCast, F] using hreal

end Q473Plus.Cad
