import Q484.MovingCompare.Chain

namespace Q484.MovingCompare

theorem conditioned_change {X Y E : Type} [Fintype Y] [NormedAddCommGroup E]
    (A : Matrix X Y ℂ) (D : Matrix Y X ℂ) (M : E → Matrix Y Y ℂ)
    {a d c : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a) (hd : ∀ i j, ‖D i j‖ ≤ d)
    (x z : E) (hm : ∀ i j, ‖M z i j - M x i j‖ ≤ c * ‖z - x‖)
    (r s : X) :
    ‖(A * M z * D) r s - (A * M x * D) r s‖ ≤
      ((Fintype.card Y : ℝ)^2 * a * c * d) * ‖z - x‖ := by
  classical
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Y, ((Fintype.card Y : ℝ) * (a * (c * ‖z - x‖))) * d := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have hj : ‖(A * (M z - M x)) r j‖ ≤
          (Fintype.card Y : ℝ) * (a * (c * ‖z - x‖)) := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _i : Y, a * (c * ‖z - x‖) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, Matrix.sub_apply]
            exact mul_le_mul (ha r i) (hm i j) (norm_nonneg _)
              ((norm_nonneg _).trans (ha r i))
          _ = _ := by simp
      exact mul_le_mul hj (hd j s) (norm_nonneg _) ((norm_nonneg _).trans hj)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Q484.MovingCompare
