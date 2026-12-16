import Mathlib

noncomputable section
namespace Q484.Arch

/- Section 3.1, line 879. The label of a frequency is its box. -/
variable {ι β : Type*} [DecidableEq β]

def blockMask (label : ι → β) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if label i = label j then A i j else 0

variable [Fintype ι] [DecidableEq ι]

theorem blockMask_opNorm_le (label : ι → β) (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (blockMask label A)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  let labels := Finset.univ.image label
  have mem (i : ι) : label i ∈ labels := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let part (b : β) : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (fun j => if b = label j then x.ofLp j else 0)
  have energy : ∑ b ∈ labels, ‖part b‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single_of_mem (label i) (mem i)]
    · simp [part]
    · intro b _ h
      simp [part, h]
  have row (i : ι) : (blockMask label A).mulVec x.ofLp i =
      (T (part (label i))).ofLp i := by
    dsimp only [T]
    rw [Matrix.ofLp_toEuclideanCLM]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : label i = label j <;> simp [blockMask, part, h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
  calc
    _ ≤ ∑ i : ι, ∑ b ∈ labels, ‖(T (part b)).ofLp i‖ ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [row i]
      exact Finset.single_le_sum (fun b _ => sq_nonneg ‖(T (part b)).ofLp i‖) (mem i)
    _ = ∑ b ∈ labels, ‖T (part b)‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [EuclideanSpace.norm_sq_eq]
    _ ≤ ∑ b ∈ labels, ‖T‖ ^ 2 * ‖part b‖ ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro b _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (part b)) 2
    _ = (‖T‖ * ‖x‖) ^ 2 := by rw [← Finset.mul_sum, energy, mul_pow]

theorem blockMask_correction_le (label : ι → β) (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (A - blockMask label A)‖ ≤
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A‖ := by
  rw [map_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (blockMask_opNorm_le label A))

end Q484.Arch
