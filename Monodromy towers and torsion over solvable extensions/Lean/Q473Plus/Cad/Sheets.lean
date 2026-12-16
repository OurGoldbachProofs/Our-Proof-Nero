import Mathlib

open MeasureTheory Filter Set Topology

namespace Q473Plus.Cad

variable {G : Type*} [Group G]

def conjugacyEvent (γ : G) (T : Set G) : Set G :=
  {g | g⁻¹ * γ * g ∈ T}

theorem conjugacyEvent_inter (γ : G) (T : ℕ → Set G) :
    (⋂ j, conjugacyEvent γ (T j)) = conjugacyEvent γ (⋂ j, T j) := by
  ext g
  simp [conjugacyEvent]

theorem conjugacyEvent_limit [MeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (γ : G) (T : ℕ → Set G) (hm : Antitone T)
    (hc : ∀ j, MeasurableSet (conjugacyEvent γ (T j))) :
    Tendsto (fun j => μ (conjugacyEvent γ (T j))) atTop
      (𝓝 (μ (conjugacyEvent γ (⋂ j, T j)))) := by
  rw [← conjugacyEvent_inter]
  have ha : Antitone (fun j => conjugacyEvent γ (T j)) :=
    fun _ _ hij _ hx => hm hij hx
  apply tendsto_measure_iInter_atTop <;>
    first
    | exact ha
    | exact fun j => (hc j).nullMeasurableSet
    | exact ⟨0, measure_ne_top μ _⟩

/-- An open patch of the conjugacy event gives an entire orbit of a
conjugate under an open subgroup, using a subgroup basis at one. -/
theorem patch_to_orbit [TopologicalSpace G] [IsTopologicalGroup G]
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V)
    (γ : G) (H : Subgroup G) (ho : (interior (conjugacyEvent γ H)).Nonempty) :
    ∃ g : G, ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ u ∈ U, u⁻¹ * (g⁻¹ * γ * g) * u ∈ H := by
  obtain ⟨g, hg⟩ := ho
  have hv : (fun u : G => g * u) ⁻¹' conjugacyEvent γ H ∈ 𝓝 (1 : G) := by
    apply (continuous_const.mul continuous_id : Continuous (fun u : G => g * u)).continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hg
  obtain ⟨U, hu, hsub⟩ := hb _ hv
  refine ⟨g, U, hu, fun u h => ?_⟩
  have he : (g * u)⁻¹ * γ * (g * u) ∈ H := hsub h
  simpa only [mul_inv_rev, mul_assoc] using he

end Q473Plus.Cad
