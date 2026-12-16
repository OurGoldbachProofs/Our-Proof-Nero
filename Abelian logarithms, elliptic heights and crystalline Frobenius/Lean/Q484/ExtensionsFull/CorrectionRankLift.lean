import Q484.Local.WholeRank
import Q484.Local.Boundary

namespace Q484.ExtensionsFull
open Q484.Local

/-- A lift chosen over the ground field has the same nonzero minors at
the receiving place. Good columns contribute no rank before correction. -/
theorem correctionLiftRank {F K J G : Type} [Field F] [Field K]
    [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]
    (σ : F →+* K) (π : Equiv.Perm (J × G))
    (raw U₀ corr lift : Matrix (J × G) (J × G) F)
    (original sample : Matrix (J × G) (J × G) K)
    (bad : Finset G)
    (good : ∀ y ∉ bad, ∀ j i, σ (raw i (j,y)) = original i (j,y))
    (hr : (lift.map σ).rank ≤
      ((raw * U₀).map σ - original + sample * (1 - (waveShear π corr).map σ)).rank) :
    lift.rank ≤ bad.card * Fintype.card J + (1-U₀).rank + (1-corr).rank := by
  have hmap : lift.rank ≤ (lift.map σ).rank := by
    obtain ⟨r,c,h⟩ := exists_rank_minor lift
    have hs : ((lift.map σ).submatrix r c).det ≠ 0 := by
      change (σ.mapMatrix (lift.submatrix r c)).det ≠ 0
      rw [← σ.map_det]
      exact fun hz => h (σ.injective (hz.trans (map_zero σ).symm))
    have hm := Matrix.rank_of_det_ne_zero hs
    rw [Fintype.card_fin] at hm
    exact hm.symm.le.trans (Matrix.rank_submatrix_le _ _ _)
  refine hmap.trans (hr.trans (whole_both_rank σ π raw U₀ corr original sample _ ?_))
  have hc : ((Finset.univ : Finset J) ×ˢ bad).card = bad.card * Fintype.card J := by
    simp [Nat.mul_comm]
  rw [← hc]
  apply offBox_rank
  rintro ⟨j,y⟩ hn i
  have hy : y ∉ bad := fun h => hn (Finset.mem_product.mpr ⟨Finset.mem_univ j,h⟩)
  exact sub_eq_zero.mpr (good y hy j i)

end Q484.ExtensionsFull
