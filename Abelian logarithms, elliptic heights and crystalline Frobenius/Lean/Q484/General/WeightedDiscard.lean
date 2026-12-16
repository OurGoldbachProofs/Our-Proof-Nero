import Q484.Local.Boundary
import Q484.Tensor.Rank

namespace Q484.General
open Q484.Local Q484.Tensor

/-- The exceptional rows are shared by every summand, so each letter
incurs one row charge regardless of the number of summands. -/
theorem weighted_discard_rank {ι Ω Ξ F Y I D : Type} [Field F]
    [Fintype Y] [DecidableEq Y] [DecidableEq I]
    (S : Finset ι) (w : Ω → ι → F) (f : Ω → ι → Ξ)
    (U : Ξ → Matrix Y Y F) (T : Finset D) (idx : Y ≃ I × ↥T) (bad : Finset I) :
    let V : Ξ → Matrix Y Y F := fun j y x => if (idx y).1 ∈ bad then 0 else U j y x
    let weightedU := fun l => ∑ j ∈ S, w l j • U (f l j)
    let weightedV := fun l => ∑ j ∈ S, w l j • V (f l j)
    ∀ word : List Ω, ((word.map weightedU).prod - (word.map weightedV).prod).rank ≤
      word.length * (bad.card * T.card) := by
  classical
  intro V weightedU weightedV
  have hr (l : Ω) : (weightedU l - weightedV l).rank ≤ bad.card * T.card := by
    let rows := (bad ×ˢ (Finset.univ (α := ↥T))).map idx.symm.toEmbedding
    have hc : rows.card = bad.card * T.card := by simp [rows]
    rw [← hc, ← Matrix.rank_transpose]
    apply offBox_rank
    intro y hy x
    have hn : (idx y).1 ∉ bad := fun h => hy (Finset.mem_map.mpr ⟨idx y,
      Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, idx.symm_apply_apply y⟩)
    simp only [Matrix.transpose_apply, Matrix.sub_apply, weightedU, weightedV,
      Matrix.sum_apply, Matrix.smul_apply]
    simp [V, hn]
  intro word
  induction word with
  | nil => simp
  | cons l word ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (word.length * _)]
    have split (A B C D : Matrix Y Y F) :
        A * B - C * D = (A-C) * B + C * (B-D) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [split]
    exact (rankSumBound _ _).trans (Nat.add_le_add
      ((Matrix.rank_mul_le_left _ _).trans (hr l))
      ((Matrix.rank_mul_le_right _ _).trans ih))

end Q484.General
