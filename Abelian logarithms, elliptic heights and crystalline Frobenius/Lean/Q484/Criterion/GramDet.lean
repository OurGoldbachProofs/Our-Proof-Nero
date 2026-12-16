import Q484.Rank.MatrixSplit

namespace Q484.Criterion

theorem gram_det {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}
    (A : Matrix I (Fin w) ℤ) (R : Matrix (Fin w) I ℤ) (h : R * A = 1) :
    (A.transpose * A).det ≠ 0 := by
  let f := Int.castRingHom ℚ
  let B := A.map f
  have hl : R.map f * B = 1 := by
    ext i j
    have h' := congrArg f (congrArg (fun M : Matrix (Fin w) (Fin w) ℤ => M i j) h)
    simpa [B, Matrix.mul_apply, Matrix.one_apply, apply_ite f] using h'
  have hr : (B.transpose * B).rank = Fintype.card (Fin w) := by
    rw [B.rank_transpose_mul_self]
    apply le_antisymm (Matrix.rank_le_card_width B)
    have hle := Matrix.rank_mul_le_right (R.map f) B
    rwa [hl, Matrix.rank_one] at hle
  obtain ⟨D, hd⟩ := Q484.Rank.matrixRightInverse (B.transpose * B) hr
  have he : f.mapMatrix (A.transpose * A) = B.transpose * B := by
    ext i j
    change f ((A.transpose * A) i j) = _
    simp [B, Matrix.mul_apply]
  intro hz
  have hz' : (B.transpose * B).det = 0 := by
    rw [← he, ← RingHom.map_det, hz, map_zero]
  have hn := congrArg Matrix.det hd
  rw [Matrix.det_mul, hz', zero_mul, Matrix.det_one] at hn
  exact zero_ne_one hn

end Q484.Criterion
