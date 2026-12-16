import Q484.Spectral.SampleProjection

namespace Q484.Spectral

variable {κ J : Type*} [Fintype κ] [Fintype J]

/-- Project the approximation before comparing it with the rounded model.
Only the target is required to be real. -/
theorem real_projection_error (Y : κ → ℝ) (S : EuclideanSpace ℂ κ)
    (model : κ → ℝ) (δ η : ℝ)
    (h : ‖realToArray Y - S‖ ≤ δ)
    (hr : ‖realToArray (fun j => (S j).re) - realToArray model‖ ≤ η) :
    ‖realToArray Y - realToArray model‖ ≤ δ + η := by
  rw [← sub_add_sub_cancel (realToArray Y) (realToArray (fun j => (S j).re))
    (realToArray model)]
  refine (norm_add_le _ _).trans
    (add_le_add (le_trans ?_ h) hr)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [PiLp.sub_apply, realToArray, WithLp.ofLp_toLp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm ((Y j : ℂ) - S j)

/-- Sample-wise rounding at 2, without conjugate pairing of the chains. -/
theorem real_sample_error (L : ℕ) (p : J → κ → Polynomial GaussianInt)
    (Y : κ → ℝ) (A : J → EuclideanSpace ℂ κ) (err : J → ℝ) (δ η : ℝ)
    (h : ‖realToArray Y - ∑ v, A v‖ ≤ δ)
    (hr : ∀ v, ‖A v - gaussianSampleArray L (p v)‖ ≤ err v)
    (hbudget : ∑ v, err v ≤ η) :
    frob (Y - (fun j => ∑ k ∈ gaussianSupport L (∑ v, p v j),
      (gaussianRealCoeff L (∑ v, p v j) k : ℝ) * (2 : ℝ) ^ k)) ≤ δ + η := by
  rw [← realToArray_norm, realToArray_sub]
  exact real_projection_error Y _ _ δ η h ((sample_real_projection L p A err hr).trans hbudget)

/-- Retain the real trace and the dyadic tail in the final discrepancy. -/
theorem real_sample_dyadic (L m : ℕ) (p : J → κ → Polynomial GaussianInt)
    (Y G : κ → ℝ) (A : J → EuclideanSpace ℂ κ) (err : J → ℝ) (δ η : ℝ)
    (h : ‖realToArray Y - realToArray G - ∑ v, A v‖ ≤ δ)
    (hr : ∀ v, ‖A v - gaussianSampleArray L (p v)‖ ≤ err v)
    (hbudget : ∑ v, err v ≤ η) :
    let s := fun j => gaussianSupport L (∑ v, p v j)
    let c := fun j => gaussianRealCoeff L (∑ v, p v j)
    frob (Y - (fun j => dyadicTrunc (s j) (c j) m) - G) ≤
      δ + η + Real.sqrt ((∑ j, (∑ i ∈ s j, |(c j i : ℝ)|) ^ 2) /
        (2 ^ (m + 1)) ^ 2) := by
  intro s c
  let model := fun j => ∑ i ∈ s j, (c j i : ℝ) * (2 : ℝ) ^ i
  have bound := real_projection_error (Y - G) (∑ v, A v) model δ η
    (by rw [realToArray_sub]; exact h) ((sample_real_projection L p A err hr).trans hbudget)
  rw [realToArray_sub] at bound
  have result := complex_to_dyadic_error Y G (realToArray model) s c m (δ + η) 0
    bound (by change ‖realToArray model - realToArray model‖ ≤ 0; simp)
  simpa only [add_zero] using result

end Q484.Spectral
