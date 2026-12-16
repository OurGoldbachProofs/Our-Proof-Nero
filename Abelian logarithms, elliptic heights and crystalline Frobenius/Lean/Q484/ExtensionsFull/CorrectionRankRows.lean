import Q484.ExtensionsFull.CorrectionRank
import Q484.Local.GroupRank
import Q484.MovingCompare.CorrectionBudget

namespace Q484.ExtensionsFull
open Q484.Local Q484.MovingCompare Q484.Upper

/-- A common correction with row groups, including a final partial group.
Only the number of groups and the total number of rows enter the estimate. -/
theorem correctionRowBounds {I G D K : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [Fintype D] {n c rows : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hn : R^31 ≤ (n:ℝ)) (hg : Fintype.card G * n ≤ 2 * rows)
    (hi : Fintype.card I = rows * Fintype.card D)
    (corr : Matrix I I K) (hc : (1 - corr).rank ≤ ∑ _g : G, c * Fintype.card D) :
    (1-corr).rank * ⌊R⌋₊^29 ≤ 2*c*Fintype.card I ∧
    ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ)) ∧
    ((1-corr).rank:ℝ)*R^29 ≤ (Fintype.card I:ℝ)*(8*(c:ℝ)) := by
  have hp : 0 ≤ R := zero_le_one.trans hR
  have h : ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ)) := by
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (correction_budget (G := G) (D := D) (c := c) R hn hg)
  refine ⟨(boxFactorLoss hR h).trans_eq (Nat.mul_comm _ _),h,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 29 ≤ 31))
    (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

theorem groupedCorrectionBounds {I G D K : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    {n c : ℕ} {R : ℝ} {t : G → ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) K)
    (hR : 1 ≤ R) (hn : R^31 ≤ (n:ℝ)) (hg : Fintype.card G * n ≤ 2 * ∑ g, t g) :
    let corr := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g))
    (1-corr).rank * ⌊R⌋₊^29 ≤ 2*c*Fintype.card I ∧
    ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ)) ∧
    ((1-corr).rank:ℝ)*R^29 ≤ (Fintype.card I:ℝ)*(8*(c:ℝ)) := by
  intro corr
  have hi : Fintype.card I = (∑ g, t g) * Fintype.card D := by
    rw [Fintype.card_congr idx, Fintype.card_sigma, Finset.sum_mul]
    simp only [Fintype.card_prod, Fintype.card_fin]
  exact correctionRowBounds hR hn hg hi corr (group_correction_rank idx U)

end Q484.ExtensionsFull
