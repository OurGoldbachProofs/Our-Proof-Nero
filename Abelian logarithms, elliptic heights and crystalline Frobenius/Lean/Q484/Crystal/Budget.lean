import Mathlib

namespace Q484.Crystal

/-- The anchor and the error budget can be checked using only the target
vectors and upper bounds for the individual approximation errors. -/
theorem hyperplane_budget {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z Y : I → E) (a : I) (D : I → ℝ) (δ : ℝ)
    (hD : ∀ i, ‖Z i - Y i‖ ≤ D i)
    (anchor : ‖φ‖ * D a < ‖φ (Z a)‖ / 2)
    (budget : ∀ i, (1 + ‖φ‖ / (‖φ (Z a)‖ / 2) * (‖Z a‖ + D a)) *
      (‖d i‖ * (D i + ‖f i / f a‖ * D a)) ≤ δ) :
    ‖φ‖ * ‖Z a - Y a‖ < ‖φ (Z a)‖ / 2 ∧
      ∀ i, (1 + ‖φ‖ / ‖φ (Y a)‖ * ‖Y a‖) *
        (‖d i‖ * (‖Z i - Y i‖ + ‖f i / f a‖ * ‖Z a - Y a‖)) ≤ δ := by
  have ha := (mul_le_mul_of_nonneg_left (hD a) (norm_nonneg φ)).trans_lt anchor
  have hp := lt_of_le_of_lt (mul_nonneg (norm_nonneg φ) (norm_nonneg (Z a - Y a))) ha
  have he := (φ.le_opNorm (Z a - Y a)).trans_lt ha
  rw [map_sub] at he
  have hl : ‖φ (Z a)‖ / 2 ≤ ‖φ (Y a)‖ := by
    linarith only [he, norm_sub_norm_le (φ (Z a)) (φ (Y a))]
  have hy : ‖Y a‖ ≤ ‖Z a‖ + D a := by
    have h := norm_sub_norm_le (Y a) (Z a)
    rw [norm_sub_rev] at h
    linarith only [h, hD a]
  have hd : 0 ≤ D a := (norm_nonneg _).trans (hD a)
  refine ⟨ha, fun i => le_trans ?_ (budget i)⟩
  refine mul_le_mul (add_le_add le_rfl ?_) ?_ (by positivity) (by positivity)
  · exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg φ) hp hl) hy
      (norm_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add (hD i)
      (mul_le_mul_of_nonneg_left (hD a) (norm_nonneg _))) (norm_nonneg _)

end Q484.Crystal
