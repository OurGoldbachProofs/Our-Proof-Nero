import Mathlib

noncomputable section
namespace Q484.Arch

/- Line 879. The frequency group may in particular be Fin d → ℤ.
   Translation beyond the retained label set gives a zero column. -/
variable {ι G : Type*} [AddCommGroup G] [DecidableEq G]

def modeMatrix (label : ι → G) (u : G) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if label i = label j + u then 1 else 0

theorem modeMatrix_outside (label : ι → G) (u : G) (j : ι)
    (hj : label j + u ∉ Set.range label) (i : ι) :
    modeMatrix label u i j = 0 := by
  exact if_neg (fun h => hj ⟨i, h⟩)

variable [Fintype ι] [DecidableEq ι]

theorem mode_opNorm_le (label : ι → G) (hlabel : Function.Injective label) (u : G) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (modeMatrix label u)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  have row (i : ι) :
      ‖(modeMatrix label u).mulVec x.ofLp i‖ ^ 2 =
        ∑ j, if label i = label j + u then ‖x.ofLp j‖ ^ 2 else 0 := by
    unfold Matrix.mulVec dotProduct
    simp only [modeMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : ∃ j, label i = label j + u
    · obtain ⟨j, hj⟩ := h
      simp [hj, hlabel.eq_iff]
    · push Not at h
      simp [h]
  have col (j : ι) :
      (∑ i, if label i = label j + u then ‖x.ofLp j‖ ^ 2 else 0) ≤ ‖x.ofLp j‖ ^ 2 := by
    by_cases h : ∃ i, label i = label j + u
    · obtain ⟨i, hi⟩ := h
      simp [← hi, hlabel.eq_iff]
    · push Not at h
      simp [h, sq_nonneg]
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, EuclideanSpace.norm_sq_eq x]
  simp_rw [row]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => col j

theorem modeSum_opNorm_le (label : ι → G) (hlabel : Function.Injective label)
    (s : Finset G) (c : G → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
      (∑ u ∈ s, c u • modeMatrix label u)‖ ≤ ∑ u ∈ s, ‖c u‖ := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mode_opNorm_le label hlabel u)

end Q484.Arch
