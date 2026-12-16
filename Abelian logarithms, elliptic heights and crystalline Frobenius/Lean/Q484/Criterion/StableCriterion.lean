import Q484.Criterion.Orbit
import Q484.Criterion.OneEquation

namespace Q484.Criterion

/-- Section 4. A single approximation at the marked vector controls all
samples. The scalar budget uses the exact anchor and the operator norms,
without using the sizes of any corrected vectors. -/
theorem stableCriterion {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Field K] (fp : K) (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (T : I → E →L[ℂ] E) (stable : ∀ i, ∀ x ∈ W, T i x ∈ W)
    (h v : E) (hv : v ∈ W) (d f : I → ℂ) (Z : I → E)
    (hZ : ∀ i, Z i = T i h) (a : I) (c : ℂ) (δ : ℝ)
    (hf : f a ≠ 0) (read : ∀ i, Φ (Z i) = c * f i)
    (anchor : ‖Φ‖ * (‖T a‖ * ‖h - v‖) < ‖Φ (Z a)‖ / 2)
    (budget : ∀ i, (1 + ‖Φ‖ / (‖Φ (Z a)‖ / 2) *
        (‖Z a‖ + ‖T a‖ * ‖h - v‖)) *
        (‖d i‖ * (‖T i‖ * ‖h - v‖ + ‖f i / f a‖ * (‖T a‖ * ‖h - v‖))) ≤ δ)
    (exclude : fp = 0 → W ⊓ LinearMap.ker Φ.toLinearMap < W →
      (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖transformedSample d f Z a i - z‖ ≤ δ) → False) :
    fp ≠ 0 := by
  have ho := orbitApprox W T stable hv Z hZ
  have ha := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ho a).2 (norm_nonneg Φ)) anchor
  obtain ⟨_, hl, hu⟩ := anchorBounds Φ ha
  have hp : 0 < ‖Φ (Z a)‖ / 2 := lt_of_le_of_lt (by positivity) anchor
  refine nonvanishing fp W Φ d f Z (fun i => T i v) a c δ hf read
    (fun i => (ho i).1) ha ?_ exclude
  intro i
  refine le_trans ?_ (budget i)
  have hdiv := div_le_div_of_nonneg_left (norm_nonneg Φ) hp hl
  have hnorm := hu.trans (add_le_add le_rfl (ho a).2)
  exact mul_le_mul (add_le_add le_rfl
    (mul_le_mul hdiv hnorm (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (ho i).2
      (mul_le_mul_of_nonneg_left (ho a).2 (norm_nonneg _))) (norm_nonneg _))
    (by positivity) (by positivity)

end Q484.Criterion
