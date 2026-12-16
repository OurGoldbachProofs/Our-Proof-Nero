import Q484.Stopping.LatticeSampling

namespace Q484.Stopping

theorem index_card_multiplicative {H : Type*} [AddCommGroup H] [Fintype H]
    (S : AddSubgroup H) [Fintype S] (m : ℕ) (hm : S.index = m) :
    Fintype.card (Multiplicative H) = m * Fintype.card (Multiplicative S) := by
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative H ≃ H),
    Fintype.card_congr (Multiplicative.toAdd : Multiplicative S ≃ S),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hm, S.index_mul_card]

theorem latticeNode_norm_le {κ : Type*} [Fintype κ] {N : ℕ} [NeZero N]
    (h : κ → ℂ) (f : Multiplicative (κ → ZMod N)) :
    ‖latticeNode h f‖ ≤ (Fintype.card κ : ℝ) * N * ‖h‖ := by
  rw [latticeNode, integralForm_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : κ, (N : ℝ) * ‖h‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      have hN : ‖(latticeLift f i : ℂ)‖ ≤ (N : ℝ) := by
        simp only [latticeLift, Int.cast_natCast, Complex.norm_natCast]
        exact_mod_cast (f.toAdd i).val_lt.le
      exact mul_le_mul hN (norm_le_pi_norm h i) (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end Q484.Stopping
