import Mathlib

open Filter Topology

namespace Q484.Geometry

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [TopologicalSpace G] [TopologicalSpace A]
    [IsTopologicalAddGroup G] [IsTopologicalAddGroup A]

/-- Translate a local right inverse at zero to lift points near every
point of the image. Only continuity of the section at zero is needed. -/
theorem isOpenMap_of_local_section (π : G →+ A) (s : A → G)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hπ : ∀ᶠ x in 𝓝 0, π (s x) = x) : IsOpenMap π := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨g, hg, rfl⟩
  have ht : Tendsto (fun x => x - π g) (𝓝 (π g)) (𝓝 0) := by
    have hc : ContinuousAt (fun x => x - π g) (π g) :=
      continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto
  have hl : Tendsto (fun x => g + s (x - π g)) (𝓝 (π g)) (𝓝 g) := by
    simpa only [hs0, add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := g)).add (hs.tendsto.comp ht)
  filter_upwards [hl (hU.mem_nhds hg), ht.eventually hπ] with x hx he
  refine ⟨g + s (x - π g), hx, ?_⟩
  change π (s (x - π g)) = x - π g at he
  rw [map_add, he, add_comm, sub_add_cancel]

/-- A torsor trivialization need not send the origin to the origin. -/
theorem isOpenMap_of_torsor_section (π : G →+ A) (s : A → G)
    (hs : ContinuousAt s 0) (hπ : ∀ᶠ x in 𝓝 0, π (s x) = x) :
    IsOpenMap π := by
  refine isOpenMap_of_local_section π (fun x => s x - s 0)
    (hs.sub continuousAt_const) (sub_self _) ?_
  have h0 : π (s 0) = 0 := hπ.self_of_nhds
  filter_upwards [hπ] with x hx
  rw [map_sub, hx, h0, sub_zero]

end Q484.Geometry
