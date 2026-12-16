import Q484.General.JointBlockDifference
import Q484.Local.WaveShear
import Q484.MovingCompare.RowSplit

/-! Section 3.4. Rank cost of the receiving-place correction at a fixed index. -/

namespace Q484.ReceivingFull

open Q484.Local

variable {K L I : Type} [Field K] [Field L] [Fintype I] [DecidableEq I]
    (ρ : K →+* L) (π : Equiv.Perm I) (A U : Matrix I I K) (O D : Matrix I I L)
    {bad : ℕ}

/-- Simultaneous permutation of the two axes and extension of scalars
do not increase the rank of the displacement from the identity. -/
theorem shear_displacement_rank :
    (1 - (waveShear π U).map ρ).rank ≤ (1 - U).rank := by
  have he : 1 - (waveShear π U).map ρ =
      ((1 : Matrix I I K).map ρ - U.map ρ).submatrix π π := by
    ext i j
    by_cases h : i = j <;> simp [waveShear, Matrix.one_apply, h]
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans (General.mapped_difference_rank ρ 1 U)

/-- The correction before the shear may already come with its own rank bound. -/
theorem bad_rank (h : (A.map ρ - O).rank ≤ bad) :
    (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank ≤ bad + (1 - U).rank :=
  (Tensor.rankSumBound _ _).trans (Nat.add_le_add h
    ((Matrix.rank_mul_le_right _ _).trans (shear_displacement_rank ρ π U)))

/-- A defect supported on exceptional rows costs at most their count. -/
theorem bad_rows (s : Finset I) (h : ∀ i ∉ s, ∀ j, ρ (A i j) = O i j) :
    (A.map ρ - O).rank ≤ s.card := by
  apply MovingCompare.rank_rows s
  intro i hi j
  exact sub_eq_zero.mpr (h i hi j)

theorem bad_rank_rows (s : Finset I) (h : ∀ i ∉ s, ∀ j, ρ (A i j) = O i j) :
    (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank ≤ s.card + (1 - U).rank :=
  bad_rank ρ π A U O D (bad_rows ρ A O s h)

/-- The previous correction is retained, with an additional charge only
for rows where its description fails. -/
theorem bad_rank_extra (R : Matrix I I L) (s : Finset I)
    (h : ∀ i ∉ s, ∀ j, ρ (A i j) - O i j = R i j) :
    (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank ≤
      R.rank + s.card + (1 - U).rank := by
  apply bad_rank
  have he : (A.map ρ - O - R).rank ≤ s.card := by
    apply MovingCompare.rank_rows s
    intro i hi j
    exact sub_eq_zero.mpr (h i hi j)
  have hr := (Tensor.rankSumBound R (A.map ρ - O - R)).trans (Nat.add_le_add le_rfl he)
  rwa [add_comm R, sub_add_cancel] at hr

/-- A correction over the ground field can be bounded using a single
receiving embedding and a comparison of ranks after that embedding. -/
theorem bad_rank_descend (E' : Matrix I I K) (h : (A.map ρ - O).rank ≤ bad)
    (hE : (E'.map ρ).rank ≤ (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank) :
    E'.rank ≤ bad + (1 - U).rank :=
  (General.rank_map_lower ρ E').trans (hE.trans (bad_rank ρ π A U O D h))

theorem bad_rank_rows_descend (E' : Matrix I I K) (s : Finset I)
    (h : ∀ i ∉ s, ∀ j, ρ (A i j) = O i j)
    (hE : (E'.map ρ).rank ≤ (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank) :
    E'.rank ≤ s.card + (1 - U).rank :=
  bad_rank_descend ρ π A U O D E' (bad_rows ρ A O s h) hE

theorem bad_rank_extra_descend (E' : Matrix I I K) (R : Matrix I I L) (s : Finset I)
    (h : ∀ i ∉ s, ∀ j, ρ (A i j) - O i j = R i j)
    (hE : (E'.map ρ).rank ≤ (A.map ρ - O + D * (1 - (waveShear π U).map ρ)).rank) :
    E'.rank ≤ R.rank + s.card + (1 - U).rank :=
  (General.rank_map_lower ρ E').trans (hE.trans (bad_rank_extra ρ π A U O D R s h))

end Q484.ReceivingFull
