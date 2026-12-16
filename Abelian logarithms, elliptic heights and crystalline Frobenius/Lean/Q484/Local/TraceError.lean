import Mathlib

namespace Q484.Local

/-- For each embedding the scalar multiplies a tensor or a tensor error.
The sum of their norms includes the multiplicity of the embeddings. -/
theorem trace_scaled_sum_bound {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (s : Finset ι) (c : ι → ℂ) (x : ι → E)
    {a b : ℝ} (hc : ∀ i ∈ s, ‖c i‖ ≤ (2 : ℝ) ^ a)
    (hx : ∑ i ∈ s, ‖x i‖ ≤ (2 : ℝ) ^ b) :
    ‖∑ i ∈ s, c i • x i‖ ≤ (2 : ℝ) ^ (a + b) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (2 : ℝ) ^ a * ‖x i‖ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- Lines 1088–1100. The hypotheses on the two unscaled sums are the
global tensor size bound and the tensor telescoping estimate, respectively.
The index can include the sample, so membership can vary by sample. -/
theorem trace_embedding_error {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (s : Finset ι) (good : ι → Prop) [DecidablePred good]
    (c : ι → ℂ) (x model : ι → E) (P R B C D : ℝ)
    (hbad : ∀ i ∈ s.filter (fun j => ¬ good j), ‖c i‖ ≤ (2 : ℝ) ^ (-(P * R ^ B)))
    (hgood : ∀ i ∈ s.filter good, ‖c i‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)))
    (hsize : ∑ i ∈ s.filter (fun j => ¬ good j), ‖x i‖ ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (herr : ∑ i ∈ s.filter good, ‖x i - model i‖ ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) :
    ‖(∑ i ∈ s, c i • x i) - ∑ i ∈ s.filter good, c i • model i‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) := by
  have split : (∑ i ∈ s, c i • x i) - (∑ i ∈ s.filter good, c i • model i) =
      (∑ i ∈ s.filter (fun j => ¬ good j), c i • x i) +
      ∑ i ∈ s.filter good, c i • (x i - model i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not s good (fun i => c i • x i)]
    abel
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add (trace_scaled_sum_bound _ c x hbad hsize) ?_)
  rw [show -(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1) =
      P * R ^ (B + C + 2) + (-(P * R ^ D) + 2 * P * R ^ (B - 1)) by ring]
  exact trace_scaled_sum_bound _ c (fun i => x i - model i) hgood herr

end Q484.Local
