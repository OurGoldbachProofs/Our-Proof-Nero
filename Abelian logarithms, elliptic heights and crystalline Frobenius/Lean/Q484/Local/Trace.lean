import Mathlib

namespace Q484.Local

open scoped BigOperators

/-- Lines 1061–1071. The good set may be chosen separately for each sample.
The weights are normalized over all archimedean embeddings. -/
theorem trace_radius_lower_bound {ι : Type*} (places : Finset ι)
    (good : ι → Prop) [DecidablePred good] (w : ι → ℝ)
    (hw : ∀ i ∈ places, 0 ≤ w i) (ht : ∑ i ∈ places, w i = 1)
    {P R B C : ℝ} (hp : 0 < P) (hr : 0 < R)
    (hg : R ^ (-C) ≤ ∑ i ∈ places.filter good, w i) :
    P * (R ^ (B + 2) - R ^ B) ≤
      ∑ i ∈ places, w i * (if good i then P * R ^ (B + C + 2) else -(P * R ^ B)) := by
  have he : R ^ (-C) * R ^ (B + C + 2) = R ^ (B + 2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = R ^ (-C) * (P * R ^ (B + C + 2)) - (∑ i ∈ places, w i) * (P * R ^ B) := by
      rw [ht, ← he]
      ring
    _ ≤ (∑ i ∈ places.filter good, w i) * (P * R ^ (B + C + 2)) -
        (∑ i ∈ places, w i) * (P * R ^ B) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hg (by positivity)) le_rfl
    _ ≤ _ := by
      rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hwi := hw i hi
      by_cases h : good i
      · simp only [if_pos h]
        exact sub_le_self _ (by positivity)
      · simp [h]

/-- Lines 1068–1073. The preceding global size estimate supplies hcost.
Application of Fan–Wan Lemma 5.2 to the finite congruences is separate. -/
theorem trace_radius_budget {ι : Type*} (places : Finset ι)
    (good : ι → Prop) [DecidablePred good] (w : ι → ℝ)
    (hw : ∀ i ∈ places, 0 ≤ w i) (ht : ∑ i ∈ places, w i = 1)
    {P R B C cost : ℝ} (hp : 0 < P) (hr : 2 ≤ R)
    (hg : R ^ (-C) ≤ ∑ i ∈ places.filter good, w i)
    (hcost : cost ≤ P * R ^ (B - 1)) :
    cost < ∑ i ∈ places, w i *
      (if good i then P * R ^ (B + C + 2) else -(P * R ^ B)) := by
  have hr0 : 0 < R := by linarith
  refine lt_of_lt_of_le ?_ (trace_radius_lower_bound places good w hw ht hp hr0 hg)
  refine lt_of_le_of_lt hcost (mul_lt_mul_of_pos_left ?_ hp)
  have hmono : R ^ (B - 1) ≤ R ^ B :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsq : (2 : ℝ) < R ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  rw [Real.rpow_add hr0]
  linarith [mul_lt_mul_of_pos_left hsq (Real.rpow_pos_of_pos hr0 B)]

end Q484.Local
