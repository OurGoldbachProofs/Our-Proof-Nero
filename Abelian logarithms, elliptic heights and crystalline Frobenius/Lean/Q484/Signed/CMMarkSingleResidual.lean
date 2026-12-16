import Q484.Tensor.Rank

namespace Q484.Signed

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem cm_mark_single_residual {K : Type*} [NormedField K] [IsUltrametricDist K]
    (L Dstar D C Ehat : Matrix X X K) {δ : ℝ}
    (hd : ∀ i j, ‖Dstar i j - D i j‖ ≤ δ)
    (he : ∀ i j, ‖(L - Dstar + D * (1 - C)) i j - Ehat i j‖ ≤ δ)
    (i j : X) : ‖L i j - (D * C + Ehat) i j‖ ≤ δ := by
  have h : L - (D * C + Ehat) =
      (Dstar - D) + ((L - Dstar + D * (1 - C)) - Ehat) := by
    rw [mul_sub, mul_one]
    abel
  rw [← Matrix.sub_apply, h, Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hd i j) (he i j))

theorem cm_mark_single_rank {K : Type*} [Field K] (L Dstar D C : Matrix X X K) :
    (L - Dstar + D * (1 - C)).rank ≤ (L - Dstar).rank + (1 - C).rank :=
  (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl (Matrix.rank_mul_le_right _ _))

end Q484.Signed
