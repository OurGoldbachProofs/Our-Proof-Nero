import Q484.Local.ReindexCorrection
import Q484.Local.ReceivingCorrection

namespace Q484.Local

variable {F K I D : Type*} [Field F] [NormedField K] [DecidableEq D] {t c : ℕ}

theorem receiving_reindexed_bound (σ : F →+* K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (e : I ≃ Fin t × D) (U : Matrix (Fin c) (Fin t) F)
    (R : ℝ) (hr : 0 ≤ R) (hu : ∀ i j, ‖σ (U i j)‖ ≤ R) (i j : I) :
    ‖σ (reindexedCorrection e U i j)‖ ≤ max 1 R := by
  have hn (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (ultra _ _).trans (max_le ih (norm_one.le))
  rw [reindexedCorrection, Matrix.submatrix_apply, Matrix.sub_apply, map_sub, sub_eq_add_neg]
  refine (ultra _ _).trans (max_le_max ?_ ?_)
  · rw [Matrix.one_apply]
    split <;> simp
  · rw [norm_neg, rowTensor, Matrix.of_apply]
    split
    · rw [Matrix.mul_apply, map_sum]
      apply receiving_sum ultra _ hr
      intro k
      rw [map_mul, norm_mul]
      have h : ‖σ (rowVandermonde (rowNode (s := t) F) c (e i).1 k)‖ ≤ 1 := by
        change ‖σ ((((e i).1.val : F) + 1) ^ k.val)‖ ≤ 1
        rw [map_pow, norm_pow, map_add, map_natCast, map_one]
        exact pow_le_one₀ (norm_nonneg _) (by simpa only [Nat.cast_succ] using hn ((e i).1.val + 1))
      exact (mul_le_mul h (hu k _) (norm_nonneg _) zero_le_one).trans (one_mul R).le
    · simpa using hr

end Q484.Local
