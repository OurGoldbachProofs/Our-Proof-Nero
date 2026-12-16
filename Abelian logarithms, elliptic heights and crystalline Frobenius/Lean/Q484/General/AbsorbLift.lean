import Q484.Tensor.Rank
namespace Q484.General
open Q484.Tensor MvPolynomial
variable {F X W J : Type} [Field F] [Fintype X] [DecidableEq X]

theorem absorb_lift (S : Finset J) (w : J → F) (shift : J → Matrix X X (MvPolynomial W F))
    (corr c : Matrix X X F) (lift : J → Matrix X X F) :
    (∑ j ∈ S, (C (w j) : MvPolynomial W F) • (shift j * corr.map C + (lift j).map C)) + c.map C =
    (∑ j ∈ S, (C (w j) : MvPolynomial W F) • (shift j * corr.map C + (0 : Matrix X X F).map C)) +
      (c + ∑ j ∈ S, w j • lift j).map C := by
  ext i l : 1
  simp [Matrix.sum_apply, map_sum, Finset.sum_add_distrib]
  abel

theorem absorbed_lift_rank (τ : F →+* ℂ) (S : Finset J) (w : J → F)
    (c : Matrix X X F) (lift : J → Matrix X X F) {r b : ℕ} (hc : (c.map τ).rank ≤ r)
    (hl : ∀ j ∈ S, ((lift j).map τ).rank ≤ b) :
    ((c + ∑ j ∈ S, w j • lift j).map τ).rank ≤ r + S.card * b := by
  have he : (c + ∑ j ∈ S, w j • lift j).map τ =
      c.map τ + ∑ j ∈ S, τ (w j) • (lift j).map τ := by
    ext i l : 1
    simp [Matrix.sum_apply, map_sum]
  rw [he]
  refine (rankSumBound _ _).trans (Nat.add_le_add hc ?_)
  classical
  clear he
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm (s.card * b)]
    have hs : (τ (w j) • (lift j).map τ).rank ≤ ((lift j).map τ).rank := by
      simpa only [smul_mul_assoc, one_mul] using
        Matrix.rank_mul_le_right (τ (w j) • (1 : Matrix X X ℂ)) ((lift j).map τ)
    exact (rankSumBound _ _).trans (Nat.add_le_add (hs.trans (hl j (Finset.mem_insert_self _ _)))
      (ih (fun k hk => hl k (Finset.mem_insert_of_mem hk))))
end Q484.General
