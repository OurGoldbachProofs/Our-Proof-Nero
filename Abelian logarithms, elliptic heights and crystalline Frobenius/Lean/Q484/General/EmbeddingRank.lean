import Q484.Local.RankMinor

namespace Q484.General

/-- A nonzero minor at the complex embedding stays nonzero at every place. -/
theorem embedding_rank_le {X F K : Type} [Fintype X] [Field F] [Field K]
    (σ : F →+* K) (τ : F →+* ℂ) (A : Matrix X X F) :
    (A.map τ).rank ≤ (A.map σ).rank := by
  obtain ⟨r,c,h⟩ := Q484.Local.exists_rank_minor (A.map τ)
  have hd : (A.submatrix r c).det ≠ 0 := by
    intro hz
    apply h
    change (τ.mapMatrix (A.submatrix r c)).det = 0
    rw [← τ.map_det, hz, map_zero]
  have hs : ((A.map σ).submatrix r c).det ≠ 0 := by
    change (σ.mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← σ.map_det]
    intro hz
    exact hd (σ.injective (hz.trans (map_zero σ).symm))
  have hr := Matrix.rank_of_det_ne_zero hs
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

end Q484.General
