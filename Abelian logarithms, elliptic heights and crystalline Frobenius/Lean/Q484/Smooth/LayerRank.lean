import Q484.Smooth.TensorLayers
import Q484.Compression.Columns

namespace Q484.Smooth

open Finset

/-- A matrix supported on the terminal jet layers, with passive labels in A. -/
theorem layerRank {I X A R : Type*} [Fintype I] [Fintype X] [Fintype A] [Fintype R]
    {d J T : ℕ} (e : I ≃ A × (R → JetIndex d J)) (M : Matrix I X ℂ)
    (hd : 0 < d) (h : ∀ i, (e i).2 ∉ tensorBad R d J T → ∀ x, M i x = 0) :
    J * M.rank ≤ Fintype.card R * d * T * Fintype.card I := by
  classical
  let rows := ((univ : Finset A) ×ˢ tensorBad R d J T).map e.symm.toEmbedding
  have hr : (M.transpose - 0).rank ≤ rows.card := by
    apply Q484.Compression.rank_sub_le_bad_card
    intro i hi x
    have hn : (e i).2 ∉ tensorBad R d J T := by
      intro hm
      apply hi
      exact mem_map.mpr ⟨e i, mem_product.mpr ⟨mem_univ _, hm⟩, e.symm_apply_apply i⟩
    exact h i hn x
  rw [sub_zero, Matrix.rank_transpose] at hr
  have hc : rows.card = Fintype.card A * (tensorBad R d J T).card := by
    unfold rows
    rw [card_map, card_product, card_univ]
  rw [hc] at hr
  calc
    _ ≤ J * (Fintype.card A * (tensorBad R d J T).card) := Nat.mul_le_mul_left _ hr
    _ = Fintype.card A * (J * (tensorBad R d J T).card) := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_left (Fintype.card A) (tensorBad_card R d J T hd)).trans_eq ?_
      rw [Fintype.card_congr e, Fintype.card_prod]
      ring

end Q484.Smooth
