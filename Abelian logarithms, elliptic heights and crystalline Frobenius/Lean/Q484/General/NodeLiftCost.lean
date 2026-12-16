import Q484.Local.WholeRank
import Q484.General.ReplacementCost
namespace Q484.General
open Q484.Smooth Q484.Local Fintype

theorem node_lift_rank {F K X : Type} [Field F] [Field K] [Fintype X] [DecidableEq X]
    (ρ : K →+* F) (A : Matrix X X K) :
    (A.map ρ).rank = A.rank := by
  refine le_antisymm (wave_rank_scalar ρ A) ?_
  obtain ⟨r,c,h⟩ := exists_rank_minor A
  have hd : ((A.map ρ).submatrix r c).det ≠ 0 := by
    change (ρ.mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← ρ.map_det]
    exact (map_ne_zero ρ).mpr h
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

theorem node_lift_cost {F K Ξ : Type} [Field F] [Field K]
    (Λ T R G : Type) [Fintype Λ] [Fintype T] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype G] [DecidableEq G] (d J : ℕ)
    (ρ : K →+* F) (lift : Ξ → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (corr : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    {bad n c b : ℕ}
    (hl : ∀ i, ((lift i).map ρ).rank ≤ bad + (1 - corr).rank)
    (hc : (1 - corr).rank * n ≤ 2 * c * card (JetIndex d J × G))
    (hb : bad * n ≤ card (JetIndex d J × G) * b) :
    let r := bad + (1 - corr).rank
    (∀ i, (lift i).rank ≤ r) ∧
    card Λ * (card T * (card R * ((1 - corr).rank + r) *
      card (JetIndex d J × G) ^ (card R - 1))) * n ≤
    card (Λ × ((T × (R → G)) × (R → JetIndex d J))) * (card R * (b + 4*c)) := by
  intro r
  refine ⟨fun i => (node_lift_rank ρ (lift i)).symm.le.trans (hl i), ?_⟩
  apply replacement_cost Λ T R G d J
  unfold r
  rw [Nat.add_mul, Nat.add_mul]
  nlinarith only [hc, hb]
end Q484.General

