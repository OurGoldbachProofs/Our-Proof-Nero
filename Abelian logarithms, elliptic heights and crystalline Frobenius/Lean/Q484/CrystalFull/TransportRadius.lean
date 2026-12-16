import Mathlib

namespace Q484.Crystal
open Filter Topology

theorem transport_open_radius {σ K : Type*} [Finite σ] [NormedField K]
    (p : ℝ) (hp : 1 < p) (t : σ → K) (ht : ∀ i, ‖t i‖ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, ‖t i‖ ≤ p ^ (-b) := by
  have h : Continuous (fun b : ℝ => p ^ (-b)) :=
    (continuous_const : Continuous (fun _ : ℝ => p)).rpow
      (continuous_id.neg) (fun _ => Or.inl (by linarith))
  have e : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, ‖t i‖ ≤ p ^ (-b) := by
    apply eventually_all.mpr
    intro i
    have lim : Tendsto (fun b : ℝ => p ^ (-b)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun b : ℝ => p ^ (-b)) (𝓝 0) (𝓝 1) := by
        simpa using h.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (lim.eventually (Ioi_mem_nhds (ht i))).mono fun _ hb => le_of_lt hb
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  exact (pos.and e).exists

end Q484.Crystal


