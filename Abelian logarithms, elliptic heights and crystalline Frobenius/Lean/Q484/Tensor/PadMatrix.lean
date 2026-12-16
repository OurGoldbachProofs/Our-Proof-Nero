import Q484.Compression.Embedding

namespace Q484.Tensor
open Q484.Compression
open scoped Matrix.Norms.Operator
noncomputable section

variable {X Y J : Type*} [Fintype X] [DecidableEq Y]

def padLeft (e : X ↪ Y) (A : Matrix J X ℂ) := A * (inclusion e).transpose
def padRight (e : X ↪ Y) (A : Matrix X J ℂ) := inclusion e * A
def padMatrix (e : X ↪ Y) (A : Matrix X X ℂ) := inclusion e * A * (inclusion e).transpose

theorem padLeft_le (e : X ↪ Y) (A : Matrix J X ℂ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (i : J) (j : Y) :
    ‖padLeft e A i j‖ ≤ B := by
  classical
  by_cases h : ∃ x, j = e x
  · obtain ⟨x,rfl⟩ := h
    simpa [padLeft, Matrix.mul_apply, inclusion, Function.swap, e.injective.eq_iff] using ha i x
  · push Not at h
    simpa [padLeft, Matrix.mul_apply, inclusion, Function.swap, h] using hB

theorem padRight_le (e : X ↪ Y) (A : Matrix X J ℂ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (i : Y) (j : J) :
    ‖padRight e A i j‖ ≤ B := by
  classical
  by_cases h : ∃ x, i = e x
  · obtain ⟨x,rfl⟩ := h
    simpa [padRight, Matrix.mul_apply, inclusion, e.injective.eq_iff] using ha x j
  · push Not at h
    simpa [padRight, Matrix.mul_apply, inclusion, h] using hB

theorem padMatrix_le (e : X ↪ Y) (A : Matrix X X ℂ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i j, ‖A i j‖ ≤ B) (i j : Y) :
    ‖padMatrix e A i j‖ ≤ B :=
  padLeft_le e (padRight e A) hB (padRight_le e A hB ha) i j

variable [Fintype Y]

theorem inclusion_op_le (e : X ↪ Y) : ‖inclusion e‖ ≤ 1 := by
  classical
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ ((1 : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun y _ => ?_
  by_cases h : ∃ x, y = e x
  · obtain ⟨x,rfl⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [inclusion]
    · intro z _ hz
      simp [inclusion, e.injective.eq_iff, Ne.symm hz]
    · simp
  · push Not at h
    simp [inclusion, h]

theorem inclusion_transpose_op_le (e : X ↪ Y) : ‖(inclusion e).transpose‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ ((1 : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun x _ => ?_
  rw [Finset.sum_eq_single (e x)]
  · simp [inclusion]
  · intro y _ hy
    simp [inclusion, hy]
  · simp

variable [Fintype J]

theorem padLeft_norm_le (e : X ↪ Y) (A : Matrix J X ℂ) : ‖padLeft e A‖ ≤ ‖A‖ := by
  refine (Matrix.linfty_opNorm_mul A (inclusion e).transpose).trans ?_
  simpa using mul_le_mul_of_nonneg_left (inclusion_transpose_op_le e) (norm_nonneg A)

theorem padRight_norm_le (e : X ↪ Y) (A : Matrix X J ℂ) : ‖padRight e A‖ ≤ ‖A‖ := by
  refine (Matrix.linfty_opNorm_mul (inclusion e) A).trans ?_
  simpa using mul_le_mul_of_nonneg_right (inclusion_op_le e) (norm_nonneg A)

theorem padMatrix_norm_le (e : X ↪ Y) (A : Matrix X X ℂ) : ‖padMatrix e A‖ ≤ ‖A‖ :=
  (padLeft_norm_le e (padRight e A)).trans (padRight_norm_le e A)

theorem padLeft_sub (e : X ↪ Y) (A B : Matrix J X ℂ) :
    padLeft e (A - B) = padLeft e A - padLeft e B := by
  unfold padLeft
  rw [Matrix.sub_mul]

theorem padLeft_norm_sub_le (e : X ↪ Y) (A B : Matrix J X ℂ) :
    ‖padLeft e A - padLeft e B‖ ≤ ‖A-B‖ := by
  rw [← padLeft_sub]
  exact padLeft_norm_le e _

theorem padLeft_sub_le (e : X ↪ Y) (A B : Matrix J X ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) (i : J) (j : Y) :
    ‖padLeft e A i j - padLeft e B i j‖ ≤ δ := by
  have hl := padLeft_le e (A - B) hδ h i j
  rw [padLeft_sub, Matrix.sub_apply] at hl
  exact hl

theorem padRight_sub (e : X ↪ Y) (A B : Matrix X J ℂ) :
    padRight e (A - B) = padRight e A - padRight e B := by
  unfold padRight
  rw [Matrix.mul_sub]

theorem padRight_norm_sub_le (e : X ↪ Y) (A B : Matrix X J ℂ) :
    ‖padRight e A - padRight e B‖ ≤ ‖A-B‖ := by
  rw [← padRight_sub]
  exact padRight_norm_le e _

theorem padRight_sub_le (e : X ↪ Y) (A B : Matrix X J ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) (i : Y) (j : J) :
    ‖padRight e A i j - padRight e B i j‖ ≤ δ := by
  have hl := padRight_le e (A - B) hδ h i j
  rw [padRight_sub, Matrix.sub_apply] at hl
  exact hl

theorem padMatrix_sub (e : X ↪ Y) (A B : Matrix X X ℂ) :
    padMatrix e (A - B) = padMatrix e A - padMatrix e B := by
  unfold padMatrix
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem padMatrix_norm_sub_le (e : X ↪ Y) (A B : Matrix X X ℂ) :
    ‖padMatrix e A - padMatrix e B‖ ≤ ‖A-B‖ := by
  rw [← padMatrix_sub]
  exact padMatrix_norm_le e _

theorem padMatrix_sub_le (e : X ↪ Y) (A B : Matrix X X ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, ‖A i j - B i j‖ ≤ δ) (i : Y) (j : Y) :
    ‖padMatrix e A i j - padMatrix e B i j‖ ≤ δ := by
  have hl := padMatrix_le e (A - B) hδ h i j
  rw [padMatrix_sub, Matrix.sub_apply] at hl
  exact hl

end
end Q484.Tensor
