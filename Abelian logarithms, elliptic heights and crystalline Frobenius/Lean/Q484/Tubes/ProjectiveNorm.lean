import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.Tubes
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {K : Type} [Field K] (y : Spec (.of ℂ) ⟶ space ι K)

private theorem exists_chart : ∃ j, inChart y j := by
  obtain ⟨x, hx⟩ := normalized_exists y
  obtain ⟨j, hj⟩ := hx.unit
  exact ⟨j, (hx.mem j).mp (by rw [hj]; exact one_ne_zero)⟩

private theorem coord_le_length (j : ι) (hj : inChart y j) (i : ι) :
    ‖affineCoord y j hj i‖ ≤ Real.sqrt (∑ k, ‖affineCoord y j hj k‖ ^ 2) := by
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun k => ‖affineCoord y j hj k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)

theorem affineCoord_length_pos (j : ι) (hj : inChart y j) :
    0 < Real.sqrt (∑ k, ‖affineCoord y j hj k‖ ^ 2) := by
  have h := coord_le_length y j hj j
  rw [affineCoord_self, norm_one] at h
  exact zero_lt_one.trans_le h

/-- Absolute value of a homogeneous coordinate on the Euclidean unit sphere. -/
def projectiveNorm (i : ι) : ℝ :=
  let a := affineCoord y (exists_chart y).choose (exists_chart y).choose_spec
  ‖a i‖ / Real.sqrt (∑ k, ‖a k‖ ^ 2)

theorem projectiveNorm_eq (i j : ι) (hj : inChart y j) :
    projectiveNorm y i =
      ‖affineCoord y j hj i‖ / Real.sqrt (∑ k, ‖affineCoord y j hj k‖ ^ 2) := by
  let a := (exists_chart y).choose
  have ha : inChart y a := (exists_chart y).choose_spec
  have hne := (affineCoord_ne y a ha j).mpr hj
  change ‖affineCoord y a ha i‖ / Real.sqrt (∑ k, ‖affineCoord y a ha k‖ ^ 2) = _
  have hsum : (∑ k, ‖affineCoord y a ha k‖ ^ 2) =
      ‖affineCoord y a ha j‖ ^ 2 * ∑ k, ‖affineCoord y j hj k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [affineCoord_mul y a j ha hj k, norm_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    affineCoord_mul y a j ha hj i, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hne)]

theorem projectiveNorm_nonneg (i : ι) : 0 ≤ projectiveNorm y i := by
  unfold projectiveNorm
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem projectiveNorm_le_one (i : ι) : projectiveNorm y i ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_chart y
  rw [projectiveNorm_eq y i j hj, div_le_iff₀ (affineCoord_length_pos y j hj), one_mul]
  exact coord_le_length y j hj i

theorem projectiveNorm_ne (i : ι) : projectiveNorm y i ≠ 0 ↔ inChart y i := by
  obtain ⟨j, hj⟩ := exists_chart y
  rw [projectiveNorm_eq y i j hj, ← affineCoord_ne y j hj i]
  constructor
  · intro h he
    exact h (by rw [he, norm_zero, zero_div])
  · exact fun h => div_ne_zero (norm_ne_zero_iff.mpr h) (affineCoord_length_pos y j hj).ne'

theorem projectiveNorm_pos (i : ι) : 0 < projectiveNorm y i ↔ inChart y i :=
  (lt_iff_le_and_ne.trans (and_iff_right (projectiveNorm_nonneg y i))).trans
    (ne_comm.trans (projectiveNorm_ne y i))

end
end Q484.Tubes


