import Mathlib

namespace Q484.Local

/-- Lines 1004–1012. Apply the approximation theorem separately to
each entry, at one selected place only. The finite decrease in log
radius is at most the increase at infinity since its weight is ≤ 1. -/
theorem lift_radius_budget {W : Type*} (arch : Finset W)
    (weight : W → ℝ) (total : ∑ w ∈ arch, weight w = 1)
    (v : W) (hv : weight v ≤ 1) (disc cost : ℝ) (hc : 0 ≤ cost) :
    disc ≤ (∑ w ∈ arch, weight w * (disc + cost)) + weight v * (-cost) := by
  rw [← Finset.sum_mul, total, one_mul, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right hv hc]

/-- The supplied implication is the normalized, single-target specialization
of Fan–Wan Lemma 5.2. Integral constraints at the other finite places
have log radius zero. The cost and archimedean radius are uniform. -/
theorem lift_family_choice {W T K : Type*} [Field K]
    (arch : Finset W) (weight : W → ℝ) (total : ∑ w ∈ arch, weight w = 1)
    (place : T → W) (hw : ∀ t, weight (place t) ≤ 1)
    (disc cost : ℝ) (hc : 0 ≤ cost)
    (logSize : W → K → ℝ) (close : T → K → Prop)
    (approx : ∀ t : T, ∀ radius : ℝ,
      disc ≤ (∑ w ∈ arch, weight w * radius) + weight (place t) * (-cost) →
      ∃ x : K, IsIntegral ℤ x ∧ close t x ∧ ∀ w ∈ arch, logSize w x ≤ radius) :
    ∃ x : T → K, (∀ t, IsIntegral ℤ (x t)) ∧ (∀ t, close t (x t)) ∧
      ∀ t, ∀ w ∈ arch, logSize w (x t) ≤ disc + cost := by
  choose x hx using fun t => approx t (disc + cost)
    (lift_radius_budget arch weight total (place t) (hw t) disc cost hc)
  exact ⟨x, fun t => (hx t).1, fun t => (hx t).2.1, fun t => (hx t).2.2⟩

end Q484.Local
