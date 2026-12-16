import Q484.Local.RankMinor
import Q484.Local.WordUnused

namespace Q484.Local

variable {X F K S : Type} [Fintype X] [DecidableEq X] [Field F] [Field K]

private theorem rank_under_embedding (ρ : F →+* K) (A : Matrix X X F) :
    (A.map ρ).rank ≤ A.rank := by
  obtain ⟨r,c,h⟩ := exists_rank_minor (A.map ρ)
  have hd : (A.submatrix r c).det ≠ 0 := by
    intro hz
    apply h
    change (ρ.mapMatrix (A.submatrix r c)).det = 0
    rw [← ρ.map_det, hz, map_zero]
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

theorem wordLocalCost (ρ : F →+* K) (A U : Matrix X X F) (B : Matrix X X K)
    {cost : ℕ} (h : (A.map ρ - B).rank ≤ cost) :
    ((A * U).map ρ - B).rank ≤ cost + (1 - U).rank := by
  have he : (A * U).map ρ - B = (A.map ρ - B) + ((-A) * (1-U)).map ρ := by
    rw [neg_mul, mul_sub, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply,
      map_neg, map_sub]
    abel
  rw [he]
  exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add h
    ((rank_under_embedding ρ _).trans (Matrix.rank_mul_le_right _ _)))

theorem wordLocalBudget (cost : S → ℕ) (l : List S) {n unused : ℕ}
    (h : (l.map cost).sum ≤ unused) (hl : l.length ≤ n) (r : ℕ) :
    (l.map (fun s => cost s + r)).sum ≤ unused + n * r := by
  have he (w : List S) : (w.map (fun s => cost s + r)).sum =
      (w.map cost).sum + w.length * r := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, one_mul]
      omega
  rw [he]
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ hl)

end Q484.Local
