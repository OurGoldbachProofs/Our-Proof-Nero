import Q484.Mixed.InverseExp

namespace Q484.Height
open Filter Topology NormedSpace

theorem bernardi_exp_map (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K] :
    ∀ᶠ x : ℚ_[p] in 𝓝 0, algebraMap ℚ_[p] K (exp x) = exp (algebraMap ℚ_[p] K x) := by
  filter_upwards [Metric.eball_mem_nhds (0 : ℚ_[p])
    (Q484.Mixed.padic_exp_radius_pos p ℚ_[p])] with x hx
  exact algebraMap_exp_comm_of_mem_ball x hx

end Q484.Height
