import Q484.Local.SharedWave

namespace Q484.General
open Q484.Local
variable {X D F : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field F]
  {t c : ℕ}

theorem sheared_correction_rank (τ : F →+* ℂ) (π : Equiv.Perm X)
    (idx : X ≃ Fin t × D) (U : Matrix (Fin c) (Fin t) F) :
    ((waveShear π (reindexedCorrection idx U)).map τ - 1).rank ≤ c * Fintype.card D := by
  let e := π.trans idx
  let V := (rowVandermonde (rowNode (s := t) F) c).map τ
  have he : (waveShear π (reindexedCorrection idx U)).map τ - 1 =
      (rowTensor D (V * (-U.map τ))).submatrix e e := by
    ext x y : 1
    rw [Matrix.mul_neg]
    simp only [waveShear, reindexedCorrection, Matrix.sub_apply, Matrix.map_apply,
      Matrix.submatrix_apply, rowTensor, Matrix.of_apply, Matrix.one_apply, map_sub,
      Equiv.apply_eq_iff_eq, e, Equiv.trans_apply, Matrix.neg_apply, Matrix.mul_apply, V,
      map_sum, map_mul]
    split_ifs <;> simp_all
  rw [he, Matrix.rank_submatrix, rowTensor_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (rowTensor D V).rank_le_card_width)

end Q484.General
