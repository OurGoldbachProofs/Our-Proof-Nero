import Q484.Signed.CMMarkJetError

namespace Q484.Signed

variable {K X : Type} [NormedField K] [IsUltrametricDist K] [Fintype X] [DecidableEq X]
    {B : ℝ}

private theorem cm_strict_rank_pow (rank : X → ℕ) (P : Matrix X X K)
    (hz : ∀ i j, rank i ≤ rank j → P i j = 0)
    (n : ℕ) (i j : X) (hi : rank i < n) : (P^n) i j = 0 := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rank i ≤ rank k
    · rw [hz i k hk, zero_mul]
    · rw [ih k (by omega), mul_zero]

theorem cm_mark_jet_inv_bound (rank : X → ℕ) (M : Matrix X X K) (hB : 0 ≤ B)
    (h : ∀ i j, i ≠ j → ‖M i j‖ ≤ B^(rank i-rank j))
    (hz : ∀ i j, rank i ≤ rank j → i ≠ j → M i j = 0)
    (hdiag : ∀ i, ‖(M i i)⁻¹‖ ≤ 1) (hdiag_ne : ∀ i, M i i ≠ 0) :
    CMJetBound rank 1 B M⁻¹ ∧ IsUnit M.det := by
  let D := Matrix.diagonal (fun i => (M i i)⁻¹)
  let P := 1 - D * M
  have hD : CMJetBound rank 1 B D := by
    constructor
    · intro i j hij
      exact Matrix.diagonal_apply_ne _ (fun e => hij.ne (congrArg rank e))
    · intro i j
      by_cases e : i = j
      · subst j
        simpa [D] using hdiag i
      · rw [show D i j = 0 from Matrix.diagonal_apply_ne _ e, norm_zero]
        positivity
  have hpz (i j : X) (hij : rank i ≤ rank j) : P i j = 0 := by
    by_cases e : i = j
    · subst j
      simp [P, D, Matrix.diagonal_mul, hdiag_ne i]
    · simp [P, D, Matrix.diagonal_mul, Matrix.one_apply, e, hz i j hij e]
  have hP : CMJetBound rank 1 B P := by
    refine ⟨fun i j hij => hpz i j hij.le, ?_⟩
    intro i j
    by_cases e : i = j
    · subst j
      rw [hpz i i le_rfl, norm_zero]
      positivity
    simp only [P, D, Matrix.sub_apply, Matrix.one_apply, if_neg e, Matrix.diagonal_mul,
      zero_sub, norm_neg, norm_mul]
    exact mul_le_mul (hdiag i) (h i j e) (norm_nonneg _) zero_le_one
  let n := Finset.univ.sup rank
  have hn : P^(n+1) = 0 := by
    ext i j : 1
    exact cm_strict_rank_pow rank P hpz (n+1) i j
      (Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ i)))
  let G := ∑ k ∈ Finset.range (n+1), P^k
  have hleft : (G*D)*M = 1 := by
    have eq : D*M = -(P-1) := by unfold P; abel
    rw [mul_assoc, eq, mul_neg]
    unfold G
    rw [geom_sum_mul, hn, zero_sub, neg_neg]
  have ht (k : ℕ) : CMJetBound rank 1 B (P^k*D) := by
    induction k with
    | zero => simpa using hD
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      simpa only [one_mul] using hP.mul ih zero_le_one zero_le_one hB
  have hg (m : ℕ) : CMJetBound rank 1 B ((∑ k ∈ Finset.range (m+1), P^k)*D) := by
    induction m with
    | zero => simpa using hD
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul]
      exact ih.add (ht _)
  constructor
  · rw [Matrix.inv_eq_left_inv hleft]
    exact hg n
  · have hd : (G*D).det * M.det = 1 := by rw [← Matrix.det_mul, hleft, Matrix.det_one]
    exact ⟨⟨M.det, (G*D).det, (mul_comm _ _).trans hd, hd⟩, rfl⟩

end Q484.Signed
