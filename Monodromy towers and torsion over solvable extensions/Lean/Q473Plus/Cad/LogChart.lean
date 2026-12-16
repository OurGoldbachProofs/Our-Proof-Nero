import Q473Plus.Cad.TangentSpace

open Filter Topology Set

namespace Q473Plus.Cad

variable {k G A : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The local exponential chart for a closed matrix subgroup, expressed
in the same logarithm coordinates as the ambient group. -/
def logChartAtOne (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (logarithm : G → A) (K : Subgroup G) : Prop :=
  ∀ᶠ g in 𝓝 (1 : G), g ∈ K ↔ logarithm g ∈ curveSpace k ρ K

theorem tangent_proper (ρ : G →* Aˣ) (logarithm : G → A) (H : Subgroup G)
    (ht : logChartAtOne k ρ logarithm ⊤) (hh : logChartAtOne k ρ logarithm H)
    (hne : ¬ IsOpen (H : Set G)) :
    ¬ curveSpace k ρ ⊤ ≤ curveSpace k ρ H := by
  intro h
  apply hne
  apply H.isOpen_of_mem_nhds (g := 1)
  exact (ht.and hh).mono fun g hg => hg.2.mpr (h (hg.1.mp (Subgroup.mem_top _)))

theorem kernel_difference_closed (ρ : G →* Aˣ) (logarithm : G → A)
    (N H : Subgroup G) (hc : IsClosed (N : Set G))
    (hn : logChartAtOne k ρ logarithm N) (hh : logChartAtOne k ρ logarithm H)
    (hle : curveSpace k ρ N ≤ curveSpace k ρ H) :
    IsClosed ((N : Set G) \ (H : Set G)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hxN : x ∈ N
  · have hxH : x ∈ H := by
      by_contra h
      exact hx ⟨hxN, h⟩
    have hu : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      simpa [Pi.mul_def] using! (continuous_const.mul continuous_id :
        Continuous (fun y : G => x⁻¹ * y)).tendsto x
    filter_upwards [hu.eventually (hn.and hh)] with y hy
    intro h
    have hmem := hy.2.mpr (hle (hy.1.mp (N.mul_mem (N.inv_mem hxN) h.1)))
    exact h.2 (by simpa using H.mul_mem hxH hmem)
  · exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hxN)
      (fun _ hy h => hy h.1)

end Q473Plus.Cad
