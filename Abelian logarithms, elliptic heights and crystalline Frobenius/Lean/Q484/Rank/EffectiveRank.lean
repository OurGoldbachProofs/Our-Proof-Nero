import Q484.Local.RankMinor

namespace Q484.Rank

variable {m n : ℕ}

def effectiveRank (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  (Finset.range (min m n + 1)).sup fun k =>
    if ∃ (r : Fin k → Fin m) (c : Fin k → Fin n), (M.submatrix r c).det ≠ 0
    then k else 0

theorem effectiveRank_eq (M : Matrix (Fin m) (Fin n) ℚ) : effectiveRank M = M.rank := by
  unfold effectiveRank
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    split
    · rename_i h
      obtain ⟨r,c,h⟩ := h
      have hr := Matrix.rank_of_det_ne_zero h
      rw [Fintype.card_fin] at hr
      exact hr.symm.le.trans (M.rank_submatrix_le r c)
    · exact Nat.zero_le _
  · have hb : M.rank ≤ min m n := by
      exact le_min (by simpa using M.rank_le_card_height) (by simpa using M.rank_le_card_width)
    have h := Q484.Local.exists_rank_minor M
    have hl := Finset.le_sup (f := fun k => if ∃ (r : Fin k → Fin m) (c : Fin k → Fin n),
      (M.submatrix r c).det ≠ 0 then k else 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
    rw [if_pos h] at hl
    exact hl

end Q484.Rank
