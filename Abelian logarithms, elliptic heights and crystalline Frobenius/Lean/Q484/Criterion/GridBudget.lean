import Mathlib

namespace Q484.Criterion

/-- Lines 795–805. A bound on the one-coordinate grid gives a count for
the full powered grid and the total additive loss from all its lifts. -/
theorem grid_error_budget {V W : Type} [Fintype V] [DecidableEq V]
    (s : Finset W) (t n d m c U : ℕ)
    (hdegree : t * ((n + 1) * d) + 1 ≤ m ^ c)
    (hsize : m ^ (c * Fintype.card V) ≤ 2 ^ U)
    (err : W → (V → Fin (t * ((n + 1) * d) + 1)) → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (he : ∀ v ∈ s, ∀ j, err v j ≤ ε) :
    Fintype.card (V → Fin (t * ((n + 1) * d) + 1)) ≤ 2 ^ U ∧
    (∑ v ∈ s, ∑ j, err v j) ≤ s.card * ((2 : ℝ)^U * ε) := by
  have hc : Fintype.card (V → Fin (t * ((n + 1) * d) + 1)) ≤ 2 ^ U := by
    rw [Fintype.card_fun, Fintype.card_fin]
    rw [pow_mul] at hsize
    exact (Nat.pow_le_pow_left hdegree _).trans hsize
  refine ⟨hc, ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  refine (Finset.sum_le_sum (fun j _ => he v hv j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hε

end Q484.Criterion
