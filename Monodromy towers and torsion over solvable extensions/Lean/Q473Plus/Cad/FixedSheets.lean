import Q473Plus.Cad.Ratio
import Q473Plus.Cad.Sheets
import Q473Plus.Cad.Kernel

open MeasureTheory Set Filter Topology

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The actual finite-sheet ratios converge to the mass of the limiting
conjugacy event. No normality is needed at any finite level. -/
theorem fixed_sheet_limit (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (hm : Antitone T)
    (γ : G) (F : ∀ j, Finset (G ⧸ T j)) (hf : ∀ j q, q ∈ F j ↔ γ • q = q) :
    Tendsto (fun j => ((F j).card : ENNReal) / (Fintype.card (G ⧸ T j) : ENNReal))
      atTop (𝓝 (μ (conjugacyEvent γ (⋂ j, (T j : Set G))))) := by
  have hq (j : ℕ) (q : G ⧸ T j) :
      MeasurableSet {g : G | (QuotientGroup.mk g : G ⧸ T j) = q} := by
    rw [← QuotientGroup.out_eq' q]
    have e : {g : G | (QuotientGroup.mk g : G ⧸ T j) = QuotientGroup.mk q.out} =
        (fun g : G => q.out⁻¹ * g) ⁻¹' (T j : Set G) := by
      ext g
      change (QuotientGroup.mk g : G ⧸ T j) = QuotientGroup.mk q.out ↔ q.out⁻¹ * g ∈ T j
      rw [eq_comm, QuotientGroup.eq]
    rw [e]
    exact ((hc j).preimage (continuous_const.mul continuous_id)).measurableSet
  have he (j : ℕ) : μ (conjugacyEvent γ (T j)) =
      ((F j).card : ENNReal) / (Fintype.card (G ⧸ T j) : ENNReal) :=
    sheet_ratio μ (T j) γ hi (hq j) (F j) (hf j)
  simp_rw [← he]
  exact conjugacyEvent_limit μ γ (fun j => (T j : Set G)) (fun _ _ h => hm h)
    (fun j => ((hc j).preimage
      (show Continuous (fun g : G => g⁻¹ * γ * g) by fun_prop)).measurableSet)

/-- The group-theoretic consequence of nonempty interior in the analytic step. -/
theorem patch_normal_closure
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (ho : (interior (conjugacyEvent γ H)).Nonempty) :
    ∃ (g : G) (U : Subgroup G), IsOpen (U : Set G) ∧
      closedLoopGroup U (g⁻¹ * γ * g) ≤ H ∧
      U ≤ Subgroup.normalizer (closedLoopGroup U (g⁻¹ * γ * g) : Set G) := by
  obtain ⟨g, U, hu, he⟩ := patch_to_orbit hb γ H ho
  refine ⟨g, U, hu, closedLoopGroup_le hc ?_, normalizes_closedLoopGroup _ _⟩
  intro u h
  simpa only [inv_inv] using he u⁻¹ (U.inv_mem h)

end Q473Plus.Cad
