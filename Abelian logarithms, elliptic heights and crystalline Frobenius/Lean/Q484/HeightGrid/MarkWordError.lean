import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Tensor

variable {K X Y Z L W : Type} [NormedField K] [IsUltrametricDist K]
    [Fintype X] {A B δ : ℝ}

theorem mark_mul_bound {P : Matrix Y X K} {Q : Matrix X Z K}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : ∀ i j, ‖P i j‖ ≤ A)
    (hq : ∀ i j, ‖Q i j‖ ≤ B) (i : Y) (j : Z) :
    ‖(P * Q) i j‖ ≤ A * B := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hp i k) (hq k j) (norm_nonneg _) hA

variable [DecidableEq X] {M D : L → Matrix X X K}

theorem mark_word_bound (hB : 1 ≤ B) (hM : ∀ l i j, ‖M l i j‖ ≤ B)
    (w : List L) (i j : X) : ‖(w.map M).prod i j‖ ≤ B^w.length := by
  have hb := zero_le_one.trans hB
  induction w generalizing i j with
  | nil => by_cases h : i = j <;> simp [h]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mark_mul_bound hb (pow_nonneg hb _) (hM l) ih i j

theorem mark_word_error (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hM : ∀ l i j, ‖M l i j‖ ≤ B) (hD : ∀ l i j, ‖D l i j‖ ≤ B)
    (he : ∀ l i j, ‖M l i j - D l i j‖ ≤ δ)
    (w : List L) (i j : X) :
    ‖(w.map M).prod i j - (w.map D).prod i j‖ ≤ δ * B^w.length := by
  have hb := zero_le_one.trans hB
  induction w generalizing i j with
  | nil => simpa using hd
  | cons l w ih =>
    have eq : M l * (w.map M).prod - D l * (w.map D).prod =
        (M l - D l) * (w.map M).prod + D l * ((w.map M).prod - (w.map D).prod) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.sub_apply, eq, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (mark_mul_bound hd (pow_nonneg hb _) (P := M l - D l)
        (fun a b => he l a b) (mark_word_bound hB hM w) i j).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hd
    · refine (mark_mul_bound hb (mul_nonneg hd (pow_nonneg hb w.length)) (hD l)
        (Q := (w.map M).prod - (w.map D).prod) (fun a b => ih a b) i j).trans ?_
      rw [pow_succ', mul_left_comm]

theorem mark_slice_error (words : W → List L) (length : ℕ)
    (hl : ∀ w, (words w).length ≤ length) (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hM : ∀ l i j, ‖M l i j‖ ≤ B) (hD : ∀ l i j, ‖D l i j‖ ≤ B)
    (he : ∀ l i j, ‖M l i j - D l i j‖ ≤ δ)
    {out : Matrix Y X K} {input : Matrix X Y K}
    (hA : 0 ≤ A) (ho : ∀ i j, ‖out i j‖ ≤ A) (hi : ∀ i j, ‖input i j‖ ≤ A)
    (i : W × Y) (j : Y) :
    ‖sliceMatrix M words out input i j - sliceMatrix D words out input i j‖ ≤
      A * (δ * B^length * A) := by
  have hb := zero_le_one.trans hB
  have hw (a b : X) :
      ‖(((words i.1).map M).prod - ((words i.1).map D).prod) a b‖ ≤ δ * B^length := by
    rw [Matrix.sub_apply]
    exact (mark_word_error hB hd hM hD he _ a b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hl _)) hd)
  simp only [sliceMatrix, Matrix.of_apply]
  rw [← Matrix.sub_apply, ← Matrix.mul_sub, ← Matrix.sub_mul]
  exact mark_mul_bound hA (by positivity) ho
    (mark_mul_bound (mul_nonneg hd (pow_nonneg hb _)) hA hw hi) i.2 j

end Q484.HeightGrid
