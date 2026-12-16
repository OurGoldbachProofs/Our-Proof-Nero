import Q484.Geometry.BallSubgroup

namespace Q484.Rank
open Filter Topology

theorem expSubgroup {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [NormedAddCommGroup V] [IsUltrametricDist V]
    (exp : V → G) (t : G → V) (hs : ContinuousAt exp 0) (hs0 : exp 0 = 0)
    (hadd : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1+z.2) = exp z.1 + exp z.2)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hinv : ∀ᶠ x in 𝓝 (0 : G), exp (t x) = x)
    (hrev : ∀ᶠ v in 𝓝 (0 : V), t (exp v) = v)
    (U : Set V) (hU : U ∈ 𝓝 0) :
    ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ ∃ B : Set V, IsOpen B ∧ B ⊆ U ∧
      t '' (H : Set G) = B ∧ (∀ x ∈ H, exp (t x) = x) ∧
      (∀ x ∈ H, ∀ y ∈ H, t (x+y) = t x + t y) := by
  have hs' : Tendsto exp (𝓝 0) (𝓝 0) := hs0 ▸ hs.tendsto
  have hu : ∀ᶠ v in 𝓝 (0 : V), v ∈ U := hU
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.mp hadd
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.mp
    (hu.and (hrev.and (hs'.eventually hinv)))
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let B := Metric.ball (0 : V) r
  have small {x : V} (hx : x ∈ B) : x ∈ U ∧ t (exp x) = x ∧ exp (t (exp x)) = exp x :=
    hb' (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right a b))
  have bound {x : V} (hx : x ∈ B) : ‖x‖ < r := by
    simpa [B, Metric.mem_ball] using hx
  have plus {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
      x+y ∈ B ∧ exp (x+y) = exp x + exp y := by
    have hm := max_lt (bound hx) (bound hy)
    constructor
    · have h : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
        simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (x+y) y 0
      simpa [B, Metric.mem_ball] using h.trans_lt hm
    · have hp : dist (x,y) (0 : V × V) < a := by
        rw [dist_zero_right, Prod.norm_def]
        exact hm.trans_le (min_le_left a b)
      exact ha' hp
  let H : AddSubgroup G :=
    { carrier := exp '' B
      zero_mem' := ⟨0, Metric.mem_ball_self hr, hs0⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨x+y, (plus hx hy).1, (plus hx hy).2⟩
      neg_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        have hn : -x ∈ B := by simpa [B, Metric.mem_ball] using bound hx
        refine ⟨-x, hn, ?_⟩
        apply eq_neg_of_add_eq_zero_left
        rw [← (plus hn hx).2, neg_add_cancel, hs0] }
  have hn : (H : Set G) ∈ 𝓝 0 := by
    have ht' : Tendsto t (𝓝 0) (𝓝 0) := ht0 ▸ ht.tendsto
    filter_upwards [hinv, ht'.eventually (Metric.ball_mem_nhds (0 : V) hr)]
      with x hx hy
    exact ⟨t x, hy, hx⟩
  refine ⟨H, ?_, B, Metric.isOpen_ball, fun _ hx => (small hx).1, ?_, ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : Tendsto (fun y : G => y - x) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : G => y - x) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc.tendsto x
    filter_upwards [h.eventually hn] with y hy
    simpa using H.add_mem hy hx
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
      rwa [(small hx).2.1]
    · intro x hx
      exact ⟨exp x, ⟨x,hx,rfl⟩, (small hx).2.1⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (small hx).2.2
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← (plus hx hy).2, (small (plus hx hy).1).2.1, (small hx).2.1, (small hy).2.1]

end Q484.Rank
