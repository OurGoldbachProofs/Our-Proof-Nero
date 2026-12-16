import Q473Plus.Cad.MatrixChart
import Q473Plus.Cad.Tower
open Set Filter Topology NormedSpace
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

theorem unbounded_tangent (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ρ : G →* Aˣ) (he : IsEmbedding (fun g => (ρ g : A)))
    (H : Subgroup G) (T : ℕ → Subgroup G)
    (hc : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (growth : Tendsto (fun j => (T j).index) atTop atTop) :
    ¬ curveSpace ℚ_[p] ρ ⊤ ≤ curveSpace ℚ_[p] ρ H := by
  have closed : IsClosed (H : Set G) := heq ▸ isClosed_iInter hc
  apply tangent_proper ρ _ H (matrix_chart hr ρ he ⊤ (by rw [Subgroup.coe_top]; exact isCompact_univ))
    (matrix_chart hr ρ he H closed.isCompact)
  intro ho
  obtain ⟨b,h⟩ := tower_avoid (fun j => (T j : Set G)) hc (fun _ _ hij => ht hij)
    _ ho.isClosed_compl (by rw [heq]; exact fun _ hx hy => hx hy)
  obtain ⟨j,hj,large⟩ := ((eventually_ge_atTop b).and (growth.eventually
    (eventually_gt_atTop H.index))).exists
  have eq : T j = H := by
    ext g
    constructor
    · intro hg
      exact not_not.mp (fun hn => h j hj g hg hn)
    · intro hg
      exact mem_iInter.mp (show g ∈ ⋂ i, (T i : Set G) by rw [heq]; exact hg) j
  change H.index < (T j).index at large
  rw [eq] at large
  exact lt_irrefl _ large
end Q473Plus.Cad
