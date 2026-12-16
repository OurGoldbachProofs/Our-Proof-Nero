import Q484.General.DeletedRaw
import Q484.Local.WordLocalCost

namespace Q484.General
open Q484.Smooth Q484.Local
variable {F K G : Type} [Field F] [Field K] [Fintype G] [DecidableEq G] {d J : ℕ}

theorem field_deleted_raw_rank (σ : F →+* K) (bad : Finset G)
    (Z₀ U : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (V : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (agree : ∀ i : JetIndex d J × G, i.2 ∉ bad → ∀ j, σ (Z₀ i j) = V i j) :
    ((Z₀ * U).map σ - V).rank ≤
      bad.card * Fintype.card (JetIndex d J) + (1 - U).rank := by
  apply wordLocalCost
  let rows := (Finset.univ (α := JetIndex d J)) ×ˢ bad
  have hc : rows.card = bad.card * Fintype.card (JetIndex d J) := by
    simp [rows, Nat.mul_comm]
  rw [← hc, ← Matrix.rank_transpose]
  apply offBox_rank
  intro i hi j
  have hn : i.2 ∉ bad := fun h => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
  rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply]
  exact sub_eq_zero.mpr (agree i hn j)

theorem field_deleteRaw_rank (σ : F →+* K) (bad : Finset G)
    (Z₀ U : Matrix (JetIndex d J × G) (JetIndex d J × G) F) :
    ((Z₀ * U).map σ - deleteRaw bad (Z₀.map σ)).rank ≤
      bad.card * Fintype.card (JetIndex d J) + (1 - U).rank :=
  wordLocalCost σ Z₀ U _ (deleteRaw_rank bad (Z₀.map σ))

end Q484.General
