import Q484.Stopping.SelectedRank
import Q484.Stopping.TargetRank19
namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter

set_option maxHeartbeats 2000000 in
theorem selected_rank19 {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
    let R := Fin k × Fin ⌈(X (m i))^3⌉₊
    let N := m i ^ k
    let x := smoothR (m i)
    ∀ (Λ A G W : Type) [Fintype Λ] [Fintype A] [Fintype G] [Fintype W] {d J bad : ℕ},
    (W × (Fin k → Fin N) ≃ (R → JetIndex d J × G)) →
    bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G →
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let Ω := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ((s + edge (k*m i) : ℕ):ℝ) / Fintype.card Ω ≤ (x^19)⁻¹ ∧
    ∀ u : Fin k → ℤ, (∀ j, (u j).natAbs ≤ m i) →
      s + edge (∑ j, (u j).natAbs) ≤ s + edge (k*m i) := by
  have hk' : 0 < k := by omega
  filter_upwards [target_rows scale hk', target_edge_scale19 scale hk,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8)] with i hr he hx
  intro R N x Λ A G W _ _ _ _ d J bad fr hb
  exact target_rank19 Λ A R G W fr hx hb hr hk' he

end Q484.Stopping

