import Q484.Smooth.GlobalShiftLift
namespace Q484.PositiveSection
open Q484.Compression Q484.Corners Q484.Smooth
open scoped Kronecker
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K]
section
variable {J : Type*} [Fintype J] {X Y Z : J → Type*}

/-- Tensor product in the basis of tuples of factor indices. -/
noncomputable def letterPiMatrix (M : ∀ j, Matrix (Y j) (X j) K) :
    Matrix (∀ j, Y j) (∀ j, X j) K :=
  Matrix.of fun y x => ∏ j, M j (y j) (x j)

theorem letterPiMatrix_apply (M : ∀ j, Matrix (Y j) (X j) K)
    (y : ∀ j, Y j) (x : ∀ j, X j) :
    letterPiMatrix M y x = ∏ j, M j (y j) (x j) := rfl

theorem letterPiMatrix_mul [DecidableEq J] [∀ j, Fintype (Y j)]
    (M : ∀ j, Matrix (Z j) (Y j) K) (N : ∀ j, Matrix (Y j) (X j) K) :
    letterPiMatrix M * letterPiMatrix N = letterPiMatrix (fun j => M j * N j) := by
  ext z x
  simp only [Matrix.mul_apply, letterPiMatrix_apply]
  rw [Fintype.prod_sum (fun j (y : Y j) => M j (z j) y * N j y (x j))]
  simp only [Finset.prod_mul_distrib]

theorem letterPiMatrix_one (X : J → Type*) [∀ j, DecidableEq (X j)] :
    letterPiMatrix (fun j => (1 : Matrix (X j) (X j) K)) = 1 := by
  ext y x
  by_cases h : y = x
  · subst y
    simp [letterPiMatrix_apply]
  · rw [letterPiMatrix_apply, Matrix.one_apply, if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Matrix.one_apply, if_neg hj]

end
section
variable {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

theorem rank_letterPiMatrix (M : ∀ j, Matrix (X j) (X j) K) :
    (letterPiMatrix M).rank ≤ ∏ j, (M j).rank := by
  choose U V h using fun j => factor_through_rank (M j)
  have eq : letterPiMatrix M = letterPiMatrix U * letterPiMatrix V := by
    rw [letterPiMatrix_mul]
    exact congrArg letterPiMatrix (funext h)
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa [Fintype.card_pi] using (letterPiMatrix U).rank_le_card_width)

set_option maxHeartbeats 600000 in
theorem rank_letterPiMatrix_difference (B M : ∀ j, Matrix (X j) (X j) K) :
    (letterPiMatrix B - letterPiMatrix M).rank ≤
      ∑ j, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) := by
  let P := fun (s : Finset J) j => if j ∈ s then B j else M j
  suffices ∀ s : Finset J, (letterPiMatrix (P s) - letterPiMatrix M).rank ≤
      ∑ j ∈ s, (B j - M j).rank * ∏ k ∈ Finset.univ.erase j, Fintype.card (X k) by
    simpa [P] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [P]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← sub_add_sub_cancel (letterPiMatrix (P (insert j s)))
      (letterPiMatrix (P s)) (letterPiMatrix M)]
    refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
    let D := fun k => if k = j then B k - M k else P s k
    have eq : letterPiMatrix (P (insert j s)) - letterPiMatrix (P s) = letterPiMatrix D := by
      ext x y
      simp only [Matrix.sub_apply, letterPiMatrix_apply]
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
    refine (rank_letterPiMatrix D).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine Nat.mul_le_mul (by simp [D]) ?_
    exact Finset.prod_le_prod' fun k _ => (D k).rank_le_card_width

end

theorem letterTensorRank (Λ T R : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T]
    [DecidableEq T] [Fintype R] [DecidableEq R] {G : Type} [Fintype G] [DecidableEq G]
    {d J : ℕ} (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K) :
    (1 - globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))).rank ≤
      Fintype.card Λ * Fintype.card T * (Fintype.card R * (1-U).rank *
        Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)) := by
  let e := fun i : Λ × ((T × (R → G)) × (R → JetIndex d J)) =>
    ((i.1, i.2.1.1), fun r => (i.2.2 r, i.2.1.2 r))
  have hinj : Function.Injective e := by
    let f := fun x : (Λ × T) × (R → JetIndex d J × G) =>
      (x.1.1, ((x.1.2, fun r => (x.2 r).2), fun r => (x.2 r).1))
    exact (show Function.LeftInverse f e from fun _ => rfl).injective
  let V := letterPiMatrix (fun _ : R => U)
  have he : 1 - globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U)) =
      ((1 : Matrix (Λ × T) (Λ × T) K) ⊗ₖ (1 - V)).submatrix e e := by
    ext i j : 1
    have h1 : (1 : Matrix (Λ × ((T × (R → G)) × (R → JetIndex d J))) (Λ × ((T × (R → G)) × (R → JetIndex d J))) K) i j =
        (1 : Matrix (Λ × T) (Λ × T) K) (e i).1 (e j).1 *
        (1 : Matrix (R → JetIndex d J × G) (R → JetIndex d J × G) K) (e i).2 (e j).2 := by
      by_cases h : i = j
      · subst j
        simp
      have hne : e i ≠ e j := fun heq => h (hinj heq)
      by_cases ha : (e i).1 = (e j).1
      · have hb : (e i).2 ≠ (e j).2 := fun hb => hne (Prod.ext ha hb)
        simp [Matrix.one_apply, h, hb]
      · simp [Matrix.one_apply, h, ha]
    rw [Matrix.sub_apply, h1, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Matrix.sub_apply, mul_sub]
    congr 1
    by_cases h : i.1 = j.1 <;> by_cases ht : i.2.1.1 = j.2.1.1 <;>
      simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply,
        e, V, Matrix.one_apply, letterPiMatrix_apply, h, ht]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_kronecker_le _ _).trans
    (Nat.mul_le_mul (by simpa only [Fintype.card_prod] using (1 : Matrix (Λ × T) (Λ × T) K).rank_le_card_width) ?_))
  have hp := rank_letterPiMatrix_difference
    (fun _ : R => (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) K)) (fun _ => U)
  rw [letterPiMatrix_one] at hp
  simpa [V, Finset.prod_const, Finset.card_erase_of_mem, Nat.mul_assoc] using hp

end Q484.PositiveSection

