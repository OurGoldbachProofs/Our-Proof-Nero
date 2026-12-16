import Q484.TraceNext.LiftOne

namespace Q484.TraceNext
open Q484.Compression Q484.Corners

/-- Regroup the original coordinates in the order used by multiJointC. -/
def originalEquiv (T Y I G J : Type) :
    (Y × ((T × (I → G)) × (I → J))) ≃ (T × Y × (I → J × G)) where
  toFun p := (p.2.1.1, p.1, fun r => (p.2.2 r, p.2.1.2 r))
  invFun p := (p.2.1, ((p.1, fun r => (p.2.2 r).2), fun r => (p.2.2 r).1))
  left_inv _ := rfl
  right_inv _ := rfl

variable (T Y : Type) [DecidableEq T] [DecidableEq Y]
    {I G J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] (i : I)

local notation "Rows" => (Y × ((T × (I → G)) × (I → J)))

noncomputable def originalShift (M : Matrix (J × G) (J × G) ℂ) : Matrix Rows Rows ℂ :=
  (registerShift T (registerShift Y (liftOne (fun _ : I => J × G) i M))).submatrix
    (originalEquiv T Y I G J) (originalEquiv T Y I G J)

theorem originalShift_add (M N : Matrix (J × G) (J × G) ℂ) :
    originalShift T Y i (M + N) = originalShift T Y i M + originalShift T Y i N := by
  unfold originalShift
  rw [liftOne_add]
  ext x y : 1
  simp only [Matrix.submatrix_apply, registerShift, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem originalShift_sub (M N : Matrix (J × G) (J × G) ℂ) :
    originalShift T Y i (M - N) = originalShift T Y i M - originalShift T Y i N := by
  unfold originalShift
  rw [liftOne_sub]
  ext x y : 1
  simp only [Matrix.submatrix_apply, registerShift, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem originalShift_bound (M : Matrix (J × G) (J × G) ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ x y, ‖M x y‖ ≤ ε) (x y : Rows) :
    ‖originalShift T Y i M x y‖ ≤ ε := by
  simp only [originalShift, Matrix.submatrix_apply, registerShift, Matrix.of_apply]
  split
  · split
    · exact liftOne_bound (fun _ : I => J × G) i M hε hM _ _
    · simpa using hε
  · simpa using hε

private theorem passiveRatio [Fintype T] {W : Type} [Fintype W]
    (M : Matrix W W ℂ) {κ : ℝ} (hr : (M.rank : ℝ) ≤ κ * Fintype.card W) :
    ((registerShift T M).rank : ℝ) ≤ κ * Fintype.card (T × W) := by
  have hz : registerShift T (0 : Matrix W W ℂ) = 0 := by
    ext x y : 1
    simp [registerShift]
  have h := registerShift_rank_sub T M 0
  rw [hz, sub_zero, sub_zero] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_left_comm κ]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

theorem originalShift_rank [Fintype T] [Fintype Y] (M : Matrix (J × G) (J × G) ℂ)
    {κ : ℝ} (hr : (M.rank : ℝ) ≤ κ * Fintype.card (J × G)) :
    ((originalShift T Y i M).rank : ℝ) ≤ κ * Fintype.card Rows := by
  unfold originalShift
  rw [Fintype.card_congr (originalEquiv T Y I G J)]
  refine (Nat.cast_le.mpr (Matrix.rank_submatrix_le _ _ _)).trans ?_
  exact passiveRatio T _ (passiveRatio Y _ (liftOne_rank (fun _ : I => J × G) i M hr))

end Q484.TraceNext
