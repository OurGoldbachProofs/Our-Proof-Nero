import Q484.Compression.KronRank

namespace Q484.General

variable {F : Type*} [Field F]
section

variable {J : Type*} [Fintype J] {X Y Z : J → Type*}

/-- Tensor product in the basis of tuples of factor indices. -/
noncomputable def fieldPi (M : ∀ j, Matrix (Y j) (X j) F) :
    Matrix (∀ j, Y j) (∀ j, X j) F :=
  Matrix.of fun y x => ∏ j, M j (y j) (x j)

theorem fieldPi_apply (M : ∀ j, Matrix (Y j) (X j) F)
    (y : ∀ j, Y j) (x : ∀ j, X j) :
    fieldPi M y x = ∏ j, M j (y j) (x j) := rfl

theorem fieldPi_mul [DecidableEq J] [∀ j, Fintype (Y j)]
    (M : ∀ j, Matrix (Z j) (Y j) F) (N : ∀ j, Matrix (Y j) (X j) F) :
    fieldPi M * fieldPi N = fieldPi (fun j => M j * N j) := by
  ext z x
  simp only [Matrix.mul_apply, fieldPi_apply]
  rw [Fintype.prod_sum (fun j (y : Y j) => M j (z j) y * N j y (x j))]
  simp only [Finset.prod_mul_distrib]

end

variable {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

theorem rank_fieldPi (M : ∀ j, Matrix (X j) (X j) F) :
    (fieldPi M).rank ≤ ∏ j, (M j).rank := by
  choose U V h using fun j => Q484.Compression.factor_through_rank (M j)
  have eq : fieldPi M = fieldPi U * fieldPi V := by
    rw [fieldPi_mul]
    exact congrArg fieldPi (funext h)
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa [Fintype.card_pi] using (fieldPi U).rank_le_card_width)

set_option maxHeartbeats 600000 in
theorem rank_fieldPi_difference (B M : ∀ j, Matrix (X j) (X j) F) :
    (fieldPi B - fieldPi M).rank ≤
      ∑ j, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) := by
  let P := fun (s : Finset J) j => if j ∈ s then B j else M j
  suffices ∀ s : Finset J, (fieldPi (P s) - fieldPi M).rank ≤
      ∑ j ∈ s, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) by
    simpa [P] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [P]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← sub_add_sub_cancel (fieldPi (P (insert j s)))
      (fieldPi (P s)) (fieldPi M)]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    let D := fun k => if k = j then B k - M k else P s k
    have eq : fieldPi (P (insert j s)) - fieldPi (P s) = fieldPi D := by
      ext x y
      simp only [Matrix.sub_apply, fieldPi_apply]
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
    refine (rank_fieldPi D).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine Nat.mul_le_mul (by simp [D]) ?_
    exact Finset.prod_le_prod' fun k _ => (D k).rank_le_card_width

end Q484.General
