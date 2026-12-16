import Q484.Local.Replacement

namespace Q484.Local

/-- Lines 998–1005. Only the corrected sample and the Taylor error
are needed for the bound on the matrix to be lifted. -/
theorem correction_size {F I : Type*} [NormedField F] [Fintype I] [DecidableEq I]
    (ultra : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original sample correction : Matrix I I F) (B : ℝ)
    (hL : ∀ i j, ‖L i j‖ ≤ B)
    (hs : ∀ i j, ‖(sample * correction) i j‖ ≤ B)
    (ht : ∀ i j, ‖(original - sample) i j‖ ≤ B) :
    ∀ i j, ‖(L - original + sample * (1 - correction)) i j‖ ≤ B := by
  have sub (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using ultra x (-y)
  intro i j
  rw [show L - original + sample * (1 - correction) =
    L - sample * correction - (original - sample) by rw [mul_sub, mul_one]; abel,
    Matrix.sub_apply, Matrix.sub_apply]
  exact (sub _ _).trans (max_le ((sub _ _).trans (max_le (hL i j) (hs i j))) (ht i j))

end Q484.Local
