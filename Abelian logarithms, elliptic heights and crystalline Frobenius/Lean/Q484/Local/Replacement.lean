import Q484.Tensor.Rank

namespace Q484.Local

/- Section 3, lines 998–1018.  The lift is over the receiving field
after scalar extension. The rank and approximation properties of the
lift are separate obligations from the arithmetic approximation step. -/
variable {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

theorem replacement_error_identity (L original sample correction lift : Matrix ι ι K) :
    L - (sample * correction + lift) =
      original - sample + ((L - original + sample * (1 - correction)) - lift) := by
  rw [mul_sub, mul_one]
  abel

theorem replacement_bounds (L original sample correction lift : Matrix ι ι K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ε : ℝ) (deleted corrected : ℕ)
    (hdel : (L - original).rank ≤ deleted)
    (hcorr : (1 - correction).rank ≤ corrected)
    (hrank : lift.rank ≤ (L - original + sample * (1 - correction)).rank)
    (htail : ∀ i j, ‖(original - sample) i j‖ ≤ ε)
    (hlift : ∀ i j, ‖(L - original + sample * (1 - correction) - lift) i j‖ ≤ ε) :
    lift.rank ≤ deleted + corrected ∧
      ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ ε := by
  constructor
  · exact hrank.trans ((Q484.Tensor.rankSumBound _ _).trans
      (Nat.add_le_add hdel ((Matrix.rank_mul_le_right _ _).trans hcorr)))
  · intro i j
    rw [replacement_error_identity L original sample correction lift, Matrix.add_apply]
    exact (ultra _ _).trans (max_le (htail i j) (hlift i j))

end Q484.Local

