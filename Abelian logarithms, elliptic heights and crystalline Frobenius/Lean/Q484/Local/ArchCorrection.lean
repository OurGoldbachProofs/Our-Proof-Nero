import Q484.Local.RightFactor

namespace Q484.Local

variable {K I D : Type*} [NormedField K] [DecidableEq I] [Fintype I]
  [DecidableEq D] [Fintype D] {c : ℕ}

/-- The block diagonal hypothesis and the tensor identity remove both
potential dimension losses from multiplication. -/
theorem arch_tensor_entry (A : Matrix (I × D) (I × D) K)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0)
    (W : Matrix I I K) (i j : I) (a b : D) :
    (A * rowTensor D W) (i,a) (j,b) = A (i,a) (i,b) * W i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [rowTensor, mul_ite]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro d _
    rw [block (i,a) (k,d) hk.symm, zero_mul]
  · simp

lemma arch_dot_bound (U : Matrix I (Fin c) K) (W : Matrix (Fin c) I K)
    (z : K) (i j : I) (X P : ℝ) (hX : 0 ≤ X)
    (hu : ∀ h, ‖U i h‖ ≤ X) (hw : ∀ h, ‖z‖ * ‖W h j‖ ≤ P) :
    ‖z * (U * W) i j‖ ≤ c * (X * P) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h : Fin c, X * P := by
      apply Finset.sum_le_sum
      intro h _
      rw [norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul (hu h) (hw h) (by positivity) hX
    _ = _ := by simp

/-- L936–944 at an infinite place. X and Y bound the two interpolation
matrices, B bounds regular rows, M bounds the full family. The final
constant has no dependence on the dimension of a row or on M. -/
theorem arch_correction_bound (x : I → K) (hx : Function.Injective x)
    (S : Finset I) (hc : S.card ≤ c) (V : Matrix (Fin c) I K)
    (A : Matrix (I × D) (I × D) K)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0)
    (X Y B M : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hM : 0 < M)
    (hu : ∀ i h, ‖rowVandermonde x c i h‖ ≤ X)
    (hl : ∀ h j, ‖rowLagrange x S c h j‖ ≤ Y)
    (hv : ∀ h j, ‖rowLagrange x S c h j - V h j‖ ≤ M⁻¹)
    (hm : ∀ i a b, ‖A (i,a) (i,b)‖ ≤ M)
    (hb : ∀ i ∉ S, ∀ a b, ‖A (i,a) (i,b)‖ ≤ B)
    (i j : I) (a b : D) :
    ‖(A * (1 - rowTensor D (rowVandermonde x c * V))) (i,a) (j,b)‖ ≤
      B + c * (X * (B * Y + 1)) := by
  have err (h : Fin c) :
      ‖A (i,a) (i,b)‖ * ‖rowLagrange x S c h j - V h j‖ ≤ 1 := by
    exact (mul_le_mul (hm i a b) (hv h j) (norm_nonneg _) hM.le).trans
      (le_of_eq (mul_inv_cancel₀ hM.ne'))
  by_cases hi : i ∈ S
  · have he := (right_factor_rows x hx S c hc V A block).2 i hi a (j,b)
    rw [he, arch_tensor_entry A block]
    refine (arch_dot_bound _ _ _ i j X (B * Y + 1) hX (hu i) ?_).trans
      (le_add_of_nonneg_left hB)
    intro h
    rw [Matrix.sub_apply]
    exact (err h).trans (le_add_of_nonneg_left (mul_nonneg hB hY))
  · rw [mul_sub, mul_one, Matrix.sub_apply, arch_tensor_entry A block]
    have hentry : ‖A (i,a) (j,b)‖ ≤ B := by
      by_cases e : i = j
      · subst j
        exact hb i hi a b
      · rw [block (i,a) (j,b) e, norm_zero]
        exact hB
    refine (norm_sub_le _ _).trans (add_le_add hentry
      (arch_dot_bound _ _ _ i j X (B * Y + 1) hX (hu i) ?_))
    intro h
    have hV : ‖V h j‖ ≤ ‖rowLagrange x S c h j‖ +
        ‖rowLagrange x S c h j - V h j‖ := by
      simpa using norm_sub_le (rowLagrange x S c h j) (rowLagrange x S c h j - V h j)
    refine (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul (hb i hi a b) (hl h j) (norm_nonneg _) hB) (err h)

end Q484.Local
