import Q484.Stopping.LatticeSampling

namespace Q484.Scales

open Q484.Stopping

theorem node_bound {κ : Type*} [Fintype κ] {N : ℕ} [NeZero N]
    (h : κ → ℂ) (f : Multiplicative (κ → ZMod N)) :
    ‖latticeNode h f‖ ≤ (N : ℝ) * ∑ i, ‖h i‖ := by
  rw [latticeNode, integralForm_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [latticeLift, Int.cast_natCast, Complex.norm_natCast]
  exact Nat.cast_le.mpr (f.toAdd i).val_lt.le

end Q484.Scales
