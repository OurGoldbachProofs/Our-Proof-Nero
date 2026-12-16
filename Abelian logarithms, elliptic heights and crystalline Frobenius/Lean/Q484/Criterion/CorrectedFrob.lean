import Q484.Criterion.CorrectedSamples
import Q484.Criterion.TraceSelection

namespace Q484.Criterion

open Q484.Tensor

variable {J I R C E : Type*} [Fintype J]

/-- Convert a uniform entrywise error to the Frobenius norm. -/
theorem corrected_frob_bound (x y : EuclideanSpace ℂ J) {b : ℝ}
    (hb : 0 ≤ b) (he : ∀ j, ‖x j - y j‖ ≤ b) :
    ‖x - y‖ ≤ Real.sqrt (Fintype.card J) * b := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hb, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : J, b ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (he j) 2
    _ = _ := by simp

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def sampleTensorFrob (coord : R → C → E →L[ℂ] ℂ) (t : ℕ) (x : E) :
    EuclideanSpace ℂ ((Fin t → R) × (Fin t → C)) :=
  WithLp.toLp 2 fun j => pathTensor (Matrix.of fun r s => coord r s x) j.1 j.2

/-- The good-place error input of selectTrace. Only the selected
embeddings require approximants. This includes t = 0. -/
theorem corrected_frob_trace_error (s : Finset I) (good : I → Prop)
    [DecidablePred good] (coord : R → C → E →L[ℂ] ℂ)
    (hc : ∀ r c, ‖coord r c‖ ≤ 1) (t : ℕ) (X Y : I → E)
    {δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ s.filter good, ‖X i - Y i‖ ≤ δ)
    (P R₀ B D : ℝ)
    (budget : (∑ i ∈ s.filter good,
      Real.sqrt (Fintype.card ((Fin t → R) × (Fin t → C))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(P * R₀ ^ D) + 2 * P * R₀ ^ (B - 1))) :
    (∑ i ∈ s.filter good,
      ‖sampleTensorFrob coord t (X i) - sampleTensorFrob coord t (Y i)‖) ≤
      (2 : ℝ) ^ (-(P * R₀ ^ D) + 2 * P * R₀ ^ (B - 1)) := by
  refine le_trans (Finset.sum_le_sum ?_) budget
  intro i hi
  have hcoord (r : R) (c : C) (x : E) : ‖coord r c x‖ ≤ ‖x‖ :=
    ((coord r c).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hc r c))
  apply corrected_frob_bound _ _ (by positivity)
  intro j
  change ‖(∏ k : Fin t, coord (j.1 k) (j.2 k) (X i)) -
    ∏ k : Fin t, coord (j.1 k) (j.2 k) (Y i)‖ ≤ _
  apply corrected_product_error (by simp) hd
  · intro k
    exact (hcoord _ _ _).trans (le_add_of_nonneg_right zero_le_one)
  · intro k
    have h := norm_sub_le (X i) (X i - Y i)
    rw [sub_sub_cancel] at h
    exact (hcoord _ _ _).trans (h.trans (add_le_add le_rfl ((he i hi).trans hd1)))
  · intro k
    rw [← map_sub]
    exact (hcoord _ _ _).trans (he i hi)

end Q484.Criterion
