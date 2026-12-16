import Mathlib

namespace Q484.Mixed
open scoped Topology

theorem unit_disk {F : Type*} [NormedField F] [IsUltrametricDist F]
    (f : F → F) (hf : f 0 = 1) (hc : ContinuousAt f 0) :
    {x | ‖f x‖ = 1} ∈ 𝓝 (0 : F) := by
  have hv : Metric.ball (1 : F) 1 ∈ 𝓝 (f 0) := by
    rw [hf]
    exact Metric.ball_mem_nhds _ zero_lt_one
  refine Filter.mem_of_superset (hc.preimage_mem_nhds hv) ?_
  intro x hx
  change dist (f x) 1 < 1 at hx
  change ‖f x‖ = 1
  have upper := IsUltrametricDist.dist_triangle_max (f x) 1 0
  have lower := IsUltrametricDist.dist_triangle_max (1 : F) (f x) 0
  rw [dist_zero_right, dist_zero_right, norm_one, max_eq_right hx.le] at upper
  rw [dist_zero_right, norm_one, dist_comm (1 : F) (f x), dist_zero_right] at lower
  exact le_antisymm upper ((le_max_iff.mp lower).resolve_left hx.not_ge)

end Q484.Mixed
