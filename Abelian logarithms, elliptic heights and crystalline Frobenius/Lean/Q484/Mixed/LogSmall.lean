import Q484.Mixed.NormalizedLog

namespace Q484.Mixed
open NormedSpace Filter Topology

theorem NormalizedLog.small {K F : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {embed : K →+* F} {f : Kˣ →* Multiplicative F}
    (h : NormalizedLog p embed f) {V : Set F} (hv : V ∈ 𝓝 (0 : F)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖embed (x : K) - 1‖ < ε →
      (f x).toAdd ∈ V ∧ exp (f x).toAdd = embed (x : K) := by
  obtain ⟨_,_,_,ho⟩ := padic_exp_local_inverse p F
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (ho _ (inter_mem hv h))
  refine ⟨ε,hε,?_⟩
  intro x hx
  obtain ⟨d,⟨hd,hlog⟩,he⟩ := hs (show embed (x : K) ∈ Metric.ball (1 : F) ε by
    rwa [Metric.mem_ball, dist_eq_norm])
  rw [hlog x 0 (by rw [zpow_zero, one_mul, he])]
  exact ⟨hd,he⟩

end Q484.Mixed

