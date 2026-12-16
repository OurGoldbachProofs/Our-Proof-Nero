import Q484.Spectral.NetworkSaving
namespace Q484.Upper
open Q484.Spectral Real

theorem edgeExpense_nonneg {x : ℕ → ℝ} {s t : ℕ} {U C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hend : x s = 1 / 2)
    (hmono : ∀ i < s, x i ≤ x (i+1)) :
    0 ≤ (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s x U C H i.val) := by
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ?_)
  intro i _
  have hπ : 0 ≤ stationProjection x s i.val := by
    unfold stationProjection
    split
    · next h => rw [h, hend]; norm_num
    · next h => exact sub_nonneg.mpr (hmono i.val (by omega))
  have hℓ : 0 ≤ stationLength x (U^20)⁻¹ s i.val := by
    unfold stationLength
    split <;> exact Real.sqrt_nonneg _
  exact add_nonneg (add_nonneg (mul_nonneg hπ hC) (mul_nonneg hℓ hH))
    (mul_nonneg hℓ (by positivity))

end Q484.Upper
