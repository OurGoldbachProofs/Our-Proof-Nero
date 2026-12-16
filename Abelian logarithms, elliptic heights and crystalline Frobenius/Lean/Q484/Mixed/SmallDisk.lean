import Mathlib

namespace Q484.Mixed
open scoped Topology

/-- A local domain at zero can be shrunk to an additive subgroup
without losing the neighbourhood property. -/
theorem small_disk {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F]
    {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ D : AddSubgroup F, (↑D : Set F) ∈ 𝓝 (0 : F) ∧ (↑D : Set F) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let D : AddSubgroup F :=
    { carrier := Metric.ball 0 r
      zero_mem' := Metric.mem_ball_self hr
      add_mem' := by
        intro x y hx hy
        simp only [Metric.mem_ball, dist_zero_right] at hx hy ⊢
        exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
      neg_mem' := by
        intro x hx
        simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx }
  exact ⟨D, Metric.ball_mem_nhds _ hr, hsub⟩

end Q484.Mixed
