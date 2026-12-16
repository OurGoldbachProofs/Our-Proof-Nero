import Q484.Spectral.GeometricCost

namespace Q484.Spectral
open Real

noncomputable def edgeExpense (n : ℕ) (x : ℕ → ℝ) (U C H : ℝ) (i : ℕ) : ℝ :=
  stationProjection x n i * C + stationLength x (U ^ 20)⁻¹ n i * H +
    stationLength x (U ^ 20)⁻¹ n i * (U ^ 100)⁻¹

theorem networkSaving (n t : ℕ) (x : ℕ → ℝ) (U C H γ data w : ℝ)
    (hU : 8 ≤ U) (hn : (n : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (h0 : x 0 = 0) (hend : x n = 1 / 2)
    (hx : ∀ i < n, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < n, x i ≤ x (i + 1))
    (hdim : C + H ≤ (n : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (n : ℝ) - 2 * H)
    (hideal : (t : ℝ) * ((∑ i ∈ Finset.range n, idealStation (U ^ 20)⁻¹ (x (i+1))) + data) ≤ w) :
    (t : ℝ) * ((∑ i : Fin (n+1), edgeExpense n x U C H i.val) + γ / 2) ≤ w := by
  obtain ⟨hγ, slack⟩ := stationSlack hU hn hg
  have hs := chainCostSaving (Finset.range (n+1)) (edgeExpense n x U C H)
    (stationProjection x n) (stationLength x (U ^ 20)⁻¹ n) C H γ (U ^ 100)⁻¹
    (fun _ _ => le_rfl) (stationProjectionSum x n h0)
    (stationLengthSum x n _ γ h0 hend hmono hg) n data _ _ hγ hdim hgap
    (idealStationSum x n _ γ data _ hg hx) slack
  rw [Fin.sum_univ_eq_sum_range]
  exact (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hs) (Nat.cast_nonneg t)).trans hideal

end Q484.Spectral
