import Mathlib

namespace Q484.Mixed

open Filter Topology

/-- Simultaneous recurrence of norm-one elements in a local field.
The exponent can be required to be a multiple of any prescribed positive
integer, for example one already chosen for the abelian coordinates. -/
theorem exists_common_unit_power
    {K ι : Type*} [NormedField K] [ProperSpace K] [Fintype ι]
    (α : ι → K) (hα : ∀ i, ‖α i‖ = 1)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ d ∣ n ∧ ∀ i, ‖α i ^ n - 1‖ < ε := by
  classical
  let u : ℕ → ι → K := fun m i => α i ^ (d * m)
  have hu : ∀ m, u m ∈ Metric.closedBall (0 : ι → K) 1 := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      simp [u, norm_pow, hα]
  obtain ⟨x, _, φ, hφ, hx⟩ :=
    (isCompact_closedBall (0 : ι → K) 1).tendsto_subseq hu
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hx) (ε / 2) (half_pos hε))
  have hdist : dist (u (φ (m + 1))) (u (φ m)) < ε := by
    refine lt_of_le_of_lt (dist_triangle _ x _) ?_
    rw [dist_comm x]
    exact (add_lt_add (hm (m + 1) (Nat.le_succ m)) (hm m le_rfl)).trans_eq
      (add_halves ε)
  refine ⟨d * (φ (m + 1) - φ m), Nat.mul_pos hd (Nat.sub_pos_of_lt
    (hφ (Nat.lt_succ_self m))), dvd_mul_right _ _, ?_⟩
  intro i
  have hi := lt_of_le_of_lt (dist_le_pi_dist (u (φ (m + 1))) (u (φ m)) i) hdist
  rw [dist_eq_norm] at hi
  have heq : (α i ^ (d * (φ (m + 1) - φ m)) - 1) * α i ^ (d * φ m) =
      u (φ (m + 1)) i - u (φ m) i := by
    dsimp [u]
    rw [sub_mul, one_mul, ← pow_add, ← Nat.mul_add,
      Nat.sub_add_cancel (hφ.monotone (Nat.le_succ m))]
  rw [← heq, norm_mul, norm_pow, hα, one_pow, mul_one] at hi
  exact hi

end Q484.Mixed
