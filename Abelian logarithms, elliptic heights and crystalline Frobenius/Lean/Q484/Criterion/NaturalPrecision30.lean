import Q484.Scales.UpperBudget

namespace Q484.Criterion
open Q484.Scales

/-- Use the same paper precision and trace order for the local gain,
the product error budget and the trace lower bound. The field cost includes
the discriminant term, and the lift cost includes the factor log₂ 3. -/
theorem naturalPrecision30 {m D n t : ℕ} {a fieldCost liftCost rate offset : ℝ}
    (hm : 0 < m) (hD : 0 < D) (h : 12 ≤ (D : ℝ) ^ (a / 2))
    (hrD : 2 ≤ rate * (D : ℝ)^a)
    (hf : fieldCost + (t : ℝ) * liftCost + rate * offset ≤ (m : ℝ) * (D : ℝ)^a)
    (ht : ((n : ℝ) + 2) * ((t : ℝ) + 1) ≤ (D : ℝ)^a) :
    0 < upperQ a m D ∧
    (m : ℝ) * (D : ℝ)^(a/2) ≤ upperQ a m D ∧
    0 ≤ precision a m D ∧
    fieldCost + 2 * (upperQ a m D : ℝ) + t * liftCost ≤
      rate * (precision a m D - offset) ∧
    (m : ℝ) ≤ 10 * precision a m D ∧
    2 * (m : ℝ) * ((n : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤
      10 * precision a m D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hl, hu⟩ := upperQ_bounds hm hD h
  have hq : (0 : ℝ) < upperQ a m D := lt_of_lt_of_le (by positivity) hl
  have ha : 1 ≤ (D : ℝ)^a := by
    have hh := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ (D : ℝ)^(a/2) by linarith) (show 1 ≤ (D : ℝ)^(a/2) by linarith)
    rwa [← Real.rpow_add hd, show a/2 + a/2 = a by ring] at hh
  have he : precision a m D = (m : ℝ) * (D : ℝ)^a * (D : ℝ)^a := by
    unfold precision
    rw [mul_assoc, ← Real.rpow_add hd, two_mul]
  have hmD : (m : ℝ) ≤ (m : ℝ) * (D : ℝ)^a :=
    le_mul_of_one_le_right hm'.le ha
  have hp : (m : ℝ) * (D : ℝ)^a ≤ precision a m D := by
    rw [he]
    exact le_mul_of_one_le_right (hm'.le.trans hmD) ha
  refine ⟨by exact_mod_cast hq, hl, hm'.le.trans (hmD.trans hp), ?_, by linarith, ?_⟩
  · have hgain := mul_le_mul_of_nonneg_left hrD (hm'.le.trans hmD)
    rw [he]
    linarith only [hgain, hf, hu, hq]
  · have hb := mul_le_mul_of_nonneg_left ht hm'.le
    linarith only [hb, hp, hmD, hm']

end Q484.Criterion

