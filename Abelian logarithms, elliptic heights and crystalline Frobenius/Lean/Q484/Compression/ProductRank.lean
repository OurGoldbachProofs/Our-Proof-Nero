import Q484.Compression.ProductMatrix
import Q484.Compression.KronRank

namespace Q484.Compression

variable {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

theorem rank_piMatrix (M : ∀ j, Matrix (X j) (X j) ℂ) :
    (piMatrix M).rank ≤ ∏ j, (M j).rank := by
  choose U V h using fun j => factor_through_rank (M j)
  have eq : piMatrix M = piMatrix U * piMatrix V := by
    rw [piMatrix_mul]
    exact congrArg piMatrix (funext h)
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa [Fintype.card_pi] using (piMatrix U).rank_le_card_width)

set_option maxHeartbeats 600000 in
theorem rank_piMatrix_difference (B M : ∀ j, Matrix (X j) (X j) ℂ) :
    (piMatrix B - piMatrix M).rank ≤
      ∑ j, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) := by
  let P := fun (s : Finset J) j => if j ∈ s then B j else M j
  suffices ∀ s : Finset J, (piMatrix (P s) - piMatrix M).rank ≤
      ∑ j ∈ s, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) by
    simpa [P] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [P]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← sub_add_sub_cancel (piMatrix (P (insert j s)))
      (piMatrix (P s)) (piMatrix M)]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    let D := fun k => if k = j then B k - M k else P s k
    have eq : piMatrix (P (insert j s)) - piMatrix (P s) = piMatrix D := by
      ext x y
      simp only [Matrix.sub_apply, piMatrix_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun k => P s k (x k) (y k)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun k => D k (x k) (y k)) (Finset.mem_univ j)]
      have h1 : (∏ k ∈ Finset.univ.erase j, P (insert j s) k (x k) (y k)) =
          ∏ k ∈ Finset.univ.erase j, P s k (x k) (y k) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [P, (Finset.mem_erase.mp hk).1]
      have h2 : (∏ k ∈ Finset.univ.erase j, D k (x k) (y k)) =
          ∏ k ∈ Finset.univ.erase j, P s k (x k) (y k) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [D, (Finset.mem_erase.mp hk).1]
      rw [h1, h2, ← sub_mul]
      simp [D, P, hj]
    rw [eq]
    refine (rank_piMatrix D).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine Nat.mul_le_mul (by simp [D]) ?_
    exact Finset.prod_le_prod' fun k _ => (D k).rank_le_card_width

end Q484.Compression
