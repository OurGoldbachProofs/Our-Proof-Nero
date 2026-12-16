import Mathlib

namespace Q484.Tensor

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem rankSumBound (A B : Matrix ι ι K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨A.mulVecLin x, ⟨x, rfl⟩, B.mulVecLin x, ⟨x, rfl⟩,
        (Matrix.add_mulVec A B x).symm⟩
  refine (Submodule.finrank_mono h).trans ?_
  exact (Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))

/-- Lines 631–638. Charge every occurrence in a noncommutative word. -/
theorem wordCorrectionRank (w : List (Matrix ι ι K × Matrix ι ι K)) :
    ((w.map Prod.fst).prod - (w.map Prod.snd).prod).rank ≤
      (w.map fun p => (p.1 - p.2).rank).sum := by
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have split (X Y : Matrix ι ι K) :
        p.1 * X - p.2 * Y = (p.1 - p.2) * X + p.2 * (X - Y) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [split]
    exact (rankSumBound _ _).trans
      (Nat.add_le_add (Matrix.rank_mul_le_left _ _)
        ((Matrix.rank_mul_le_right _ _).trans ih))

/-- Lines 663–674. The layer factorization is supplied by the degree count. -/
theorem cornerCorrectionRank [Fintype κ] (P C M R : Matrix ι ι K)
    (U : Matrix ι κ K) (V : Matrix κ ι K)
    (layers : P * C * (1 - P) * M * P = U * V) :
    ((P * C * M * P - P * C * P * M * P) * R).rank ≤ Fintype.card κ := by
  rw [mul_sub, mul_one, sub_mul, sub_mul] at layers
  rw [layers]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

/-- Lines 695–703. Padding keeps the input-output contraction. -/
theorem paddedContraction [Fintype κ]
    (i : Matrix κ ι K) (p : Matrix ι κ K) (hi : p * i = 1)
    (A B C : Matrix ι ι K) :
    (A * p) * (i * B * p) * (i * C) = A * B * C := by
  have cancel (X : Matrix ι ι K) : p * (i * X) = X := by
    rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  simp only [Matrix.mul_assoc, cancel]

end Q484.Tensor
