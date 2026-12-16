import Q484.Stopping.TargetRank
import Q484.Scales.CoordinateSize

namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter

theorem target_rows_real {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, (Fintype.card (Fin k × Fin ⌈(X (m i))^3⌉₊) : ℝ) ≤ smoothR (m i) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (coordinate_half_varying hk k),
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def zero_lt_one] with i hm hv hu
  have hu' : (auxU k (m i):ℝ) ≤ smoothR (m i) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _), one_mul] using hu
  have he : k*(1+⌈(X (m i))^3⌉₊)^k ≤ auxU k (m i) / 2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (Nat.pow_le_pow_left hm _).trans hv
  have hl : ⌈(X (m i))^3⌉₊ ≤ (1+⌈(X (m i))^3⌉₊)^k :=
    (Nat.le_add_left _ 1).trans (Nat.le_self_pow hk.ne' _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.cast_le.mpr ((Nat.mul_le_mul_left k hl).trans
    (he.trans (Nat.div_le_self _ 2)))).trans hu'

theorem target_rows {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, Fintype.card (Fin k × Fin ⌈(X (m i))^3⌉₊) ≤ ⌈smoothR (m i)⌉₊^2 := by
  filter_upwards [target_rows_real scale hk] with i hi
  exact (Nat.cast_le.mp (hi.trans (Nat.le_ceil _))).trans (Nat.le_self_pow (by decide) _)

set_option maxHeartbeats 2000000 in
theorem selected_rank {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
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
    ((s + edge (k*m i) : ℕ):ℝ) / Fintype.card Ω ≤ (x^18)⁻¹ ∧
    ∀ u : Fin k → ℤ, (∀ j, (u j).natAbs ≤ m i) →
      s + edge (∑ j, (u j).natAbs) ≤ s + edge (k*m i) := by
  have hk' : 0 < k := by omega
  filter_upwards [target_rows scale hk', target_edge_scale scale hk,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8)] with i hr he hx
  intro R N x Λ A G W _ _ _ _ d J bad fr hb
  exact target_rank Λ A R G W fr hx hb hr hk' he

end Q484.Stopping

