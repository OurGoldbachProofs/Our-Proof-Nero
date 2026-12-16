import Q484.Corners.Lift

namespace Q484.TraceNext
open Q484.Compression Q484.Corners
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Type)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (i : I)

/-- A single active register, with identity on every other register. -/
noncomputable def liftOne (M : Matrix (A i) (A i) ℂ) :
    Matrix (∀ j, A j) (∀ j, A j) ℂ :=
  Matrix.of fun x y => if (∀ j, j ≠ i → x j = y j) then M (x i) (y i) else 0

theorem liftOne_apply (M : Matrix (A i) (A i) ℂ) (x y : ∀ j, A j) :
    liftOne A i M x y = if (∀ j, j ≠ i → x j = y j) then M (x i) (y i) else 0 := rfl

theorem liftOne_add (M N : Matrix (A i) (A i) ℂ) :
    liftOne A i (M + N) = liftOne A i M + liftOne A i N := by
  ext x y : 1
  simp only [Matrix.add_apply, liftOne_apply]
  split <;> simp

theorem liftOne_sub (M N : Matrix (A i) (A i) ℂ) :
    liftOne A i (M - N) = liftOne A i M - liftOne A i N := by
  ext x y : 1
  simp only [Matrix.sub_apply, liftOne_apply]
  split <;> simp

theorem liftOne_bound (M : Matrix (A i) (A i) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ x y, ‖M x y‖ ≤ ε) (x y : ∀ j, A j) : ‖liftOne A i M x y‖ ≤ ε := by
  rw [liftOne_apply]
  split
  · exact hM _ _
  · simpa using hε

/-- The passive coordinates precede the active coordinate in registerShift. -/
def liftOneSplit : (∀ j, A j) ≃ ((∀ j : {j : I // j ≠ i}, A j.val) × A i) where
  toFun x := (fun j => x j.val, x i)
  invFun p j := if h : j = i then h.symm ▸ p.2 else p.1 ⟨j,h⟩
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp

theorem liftOne_as_registerShift (M : Matrix (A i) (A i) ℂ) :
    liftOne A i M = (registerShift (∀ j : {j : I // j ≠ i}, A j.val) M).submatrix
      (liftOneSplit A i) (liftOneSplit A i) := by
  ext x y : 1
  have he : (liftOneSplit A i x).1 = (liftOneSplit A i y).1 ↔
      ∀ j, j ≠ i → x j = y j := by
    constructor
    · intro h j hj
      exact congrFun h ⟨j,hj⟩
    · intro h
      exact funext fun j => h j.val j.property
  simp only [liftOne_apply, Matrix.submatrix_apply, registerShift, Matrix.of_apply, he] <;> rfl

theorem liftOne_rank_nat (M : Matrix (A i) (A i) ℂ) :
    (liftOne A i M).rank ≤ Fintype.card (∀ j : {j : I // j ≠ i}, A j.val) * M.rank := by
  let T := ∀ j : {j : I // j ≠ i}, A j.val
  have hz : registerShift T (0 : Matrix (A i) (A i) ℂ) = 0 := by
    ext x y : 1
    simp [registerShift]
  rw [liftOne_as_registerShift]
  refine (Matrix.rank_submatrix_le _ _ _).trans ?_
  simpa only [hz, sub_zero] using registerShift_rank_sub T M 0

theorem liftOne_rank (M : Matrix (A i) (A i) ℂ) {κ : ℝ}
    (hr : (M.rank : ℝ) ≤ κ * Fintype.card (A i)) :
    ((liftOne A i M).rank : ℝ) ≤ κ * Fintype.card (∀ j, A j) := by
  refine (Nat.cast_le.mpr (liftOne_rank_nat A i M)).trans ?_
  rw [Fintype.card_congr (liftOneSplit A i), Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

end Q484.TraceNext
