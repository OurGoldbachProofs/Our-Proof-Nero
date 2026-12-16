import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [NormedAddCommGroup V]

/-- The image of a sufficiently small ball is an open subgroup. Only
the inverse identity on the group side is needed. -/
theorem openSubgroup_of_chart (t : G → V) (s : V → G)
    (F : V × V → V) (I : V → V)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hinv : ∀ᶠ x in 𝓝 (0 : G), s (t x) = x)
    (hadd : ∀ᶠ z in 𝓝 (0 : V × V), s (F z) = s z.1 + s z.2)
    (hneg : ∀ᶠ z in 𝓝 (0 : V), s (I z) = -s z)
    (hballs : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (∀ x y : V, ‖x‖ < r → ‖y‖ < r → ‖F (x,y)‖ < r) ∧
      (∀ x : V, ‖x‖ < r → ‖I x‖ < r))
    (W : Set G) (hW : W ∈ 𝓝 0) :
    ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ W := by
  have hsw : ∀ᶠ z in 𝓝 (0 : V), s z ∈ W :=
    hs.preimage_mem_nhds (hs0.symm ▸ hW : W ∈ 𝓝 (s 0))
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.mp hadd
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.mp (hneg.and hsw)
  obtain ⟨ε, hε, hbound⟩ := hballs
  let r := min ε (min a b)
  have hr : 0 < r := lt_min hε (lt_min ha hb)
  have hra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hF, hI⟩ := hbound r hr (min_le_left _ _)
  have hbsmall (z : V) (hz : ‖z‖ < r) : s (I z) = -s z ∧ s z ∈ W :=
    hb' (by rw [dist_zero_right]; exact hz.trans_le hrb)
  let H : AddSubgroup G :=
    { carrier := s '' {z : V | ‖z‖ < r}
      zero_mem' := ⟨0, by simpa using hr, hs0⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        refine ⟨F (x,y), hF x y hx hy, ?_⟩
        have hp : dist (x,y) (0 : V × V) < a := by
          rw [dist_zero_right, Prod.norm_def]
          exact (max_lt hx hy).trans_le hra
        exact ha' hp
      neg_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨I x, hI x hx, (hbsmall x hx).1⟩ }
  have hn : (H : Set G) ∈ 𝓝 0 := by
    have ht' : Tendsto t (𝓝 0) (𝓝 0) := ht0 ▸ ht.tendsto
    filter_upwards [hinv, ht'.eventually (Metric.ball_mem_nhds (0 : V) hr)]
      with x hx hy
    exact ⟨t x, by simpa [Metric.mem_ball] using hy, hx⟩
  refine ⟨H, ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : Tendsto (fun y : G => y - x) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : G => y - x) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc.tendsto x
    filter_upwards [h.eventually hn] with y hy
    simpa using H.add_mem hy hx
  · rintro _ ⟨x,hx,rfl⟩
    exact (hbsmall x hx).2

end Q484.Geometry
