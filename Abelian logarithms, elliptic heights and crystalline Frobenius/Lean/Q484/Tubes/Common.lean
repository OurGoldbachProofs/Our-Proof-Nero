import Mathlib

namespace Q484.Tubes

/-- Simultaneous choice for all conjugate sections, allowing the bad-row
test itself to depend on the grid, scale and displacement width. -/
theorem common_width {ι : Type*} [Fintype ι] (A : ℝ)
    (cost : ι → ℕ → ℝ → ℝ → ℝ)
    (h : ∀ i, ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η → cost i N R η ≤ K * (R ^ A)⁻¹) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ C)⁻¹ → 1 / (N : ℝ) ≤ η → (∑ i, cost i N R η) ≤ K * (R ^ A)⁻¹ := by
  classical
  choose c K hc hK hbound using h
  have hn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (hc i).le
  refine ⟨1 + ∑ i, c i, ∑ i, K i, by positivity, Finset.sum_nonneg (fun i _ => hK i), ?_⟩
  intro N R η hN hR hη hm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply hbound i N R η hN hR _ hm
  have hR' := zero_le_one.trans hR
  refine hη.trans ?_
  rw [← Real.rpow_neg hR', ← Real.rpow_neg hR']
  apply Real.rpow_le_rpow_of_exponent_le hR
  exact neg_le_neg ((Finset.single_le_sum (fun j _ => (hc j).le) hi).trans
    (le_add_of_nonneg_left zero_le_one))

end Q484.Tubes
