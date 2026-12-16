import Q484.Criterion.NaturalCost

namespace Q484.Criterion
open Filter Asymptotics NumberField Q484.Readout Q484.Smooth Q484.Tensor

/-- Finite receiving costs. The bound on the clearing ideal is derived
from the original denominator, before choosing any grid sample. -/
theorem receivingCost {F : Type} [Field F] [NumberField F]
    (G J : Ideal (𝓞 F)) (bits m₀ s₀ q t : ℕ)
    (height weight prec floorLoss scale radius β : ℝ)
    (hlog : normalizedLogNorm G = 2 * (bits * Real.log 2) +
      ((m₀*s₀ : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J))
    (hgain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      (2 * bits + ((m₀*s₀ : ℕ) : ℝ) * (2 * bits + normalizedLogNorm J / Real.log 2)) +
      Real.logb 2 3) ≤ weight * (prec - floorLoss))
    (hgrid : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (((m₀*s₀+2 : ℕ) : ℝ) * (2 * bits + height / Real.log 2)) ≤
      scale * radius ^ (β - 1)) :
    Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
        Real.logb 2 3) ≤ weight * (prec - floorLoss) ∧
    ∃ cost : ℝ, cost ≤ scale * radius ^ (β - 1) ∧
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (((m₀*s₀+2 : ℕ) : ℝ) * (2 * bits + height / Real.log 2)) ≤ cost := by
  refine ⟨?_, _, hgrid, le_rfl⟩
  rw [discCost, add_div, joint_denominator_bits G J bits (m₀ * s₀) hlog]
  simpa only [add_assoc] using hgain

theorem receivingCostEventually {ι : Type*} {l : Filter ι}
    (m D R localBits height scale radius : ι → ℝ) (q t m₀ s₀ bits : ι → ℕ)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (G J : ∀ i, Ideal (𝓞 (F i))) (C a weight floorLoss β : ℝ)
    (ha : 0 < a) (hw : 0 < weight) (hC : 0 ≤ C)
    (hR : Tendsto R l atTop)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hq : (fun i => (q i : ℝ)) =o[l] (fun i => m i * D i ^ a))
    (hp : ∀ᶠ i in l, 1 ≤ m i ∧ 1 ≤ D i ∧ 0 ≤ localBits i ∧ localBits i ≤ m i * R i ^ C ∧
      ((m₀ i * s₀ i : ℕ) : ℝ) + 2 ≤ R i ∧ (t i : ℝ) ≤ R i)
    (hh : ∀ᶠ i in l, height i / Real.log 2 ≤ m i * R i ^ C)
    (hβ : a + 1 ≤ β)
    (hscale : ∀ᶠ i in l, m i ≤ scale i ∧ D i ≤ radius i)
    (hc : ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) ≤ m i * R i ^ C ∧
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ)
        ≤ m i * R i ^ C ∧
      (bits i : ℝ) ≤ m i * R i ^ C ∧
      normalizedLogNorm (J i) / Real.log 2 ≤ m i * R i ^ C ∧
      normalizedLogNorm (G i) = 2 * (bits i * Real.log 2) +
        ((m₀ i * s₀ i : ℕ) : ℝ) * (2 * (bits i * Real.log 2) + normalizedLogNorm (J i))) :
    ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      2 * q i + t i * (discCost
        (G i : FractionalIdeal (nonZeroDivisors (𝓞 (F i))) (F i)) + Real.logb 2 3) ≤
      weight * (m i * D i ^ a - floorLoss) ∧
      localBits i ≤ 10 * (m i * D i ^ a) ∧
      2 * localBits i * (((m₀ i * s₀ i : ℕ) : ℝ) + 2) *
        ((0 : ℝ) + (0 + 1 : ℝ) * t i + 1) ≤ 29 * (m i * D i ^ a) ∧
      m i * D i ^ a ≤ scale i * radius i ^ (β - 1) ∧
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      q i + t i * (((m₀ i * s₀ i + 2 : ℕ) : ℝ) * (2 * bits i + height i / Real.log 2)) ≤
        m i * D i ^ a := by
  have h := naturalCost m D R localBits height q t m₀ s₀ bits F G J C a weight floorLoss
    ha hw hC hR hr hq hp hh hc
  filter_upwards [h, hp, hscale] with i hi hpar hs
  refine ⟨hi.1, hi.2.1, hi.2.2.1, ?_, hi.2.2.2⟩
  have hd := hpar.2.1
  have hd0 := zero_le_one.trans hd
  exact mul_le_mul hs.1
    ((Real.rpow_le_rpow hd0 hs.2 ha.le).trans
      (Real.rpow_le_rpow_of_exponent_le (hd.trans hs.2) (by linarith)))
    (Real.rpow_nonneg hd0 _) ((zero_le_one.trans hpar.1).trans hs.1)


theorem receivingPaperCost {ι : Type*} {l : Filter ι}
    (m D R localBits height : ι → ℝ) (q t m₀ s₀ bits : ι → ℕ)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (G J : ∀ i, Ideal (𝓞 (F i))) (C a weight floorLoss β : ℝ)
    (ha : 0 < a) (hw : 0 < weight) (hC : 0 ≤ C)
    (hR : Tendsto R l atTop)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hq : (fun i => (q i : ℝ)) =o[l] (fun i => m i * D i ^ (2 * a)))
    (hp : ∀ᶠ i in l, 1 ≤ m i ∧ 1 ≤ D i ∧ 0 ≤ localBits i ∧ localBits i ≤ m i * R i ^ C ∧
      ((m₀ i * s₀ i : ℕ) : ℝ) + 2 ≤ R i ∧ (t i : ℝ) ≤ R i)
    (hh : ∀ᶠ i in l, height i / Real.log 2 ≤ m i * D i ^ (2 * a) * R i ^ C)
    (hβ : C + 5 ≤ β)

    (hc : ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) ≤ m i * R i ^ C ∧
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ)
        ≤ m i * R i ^ C ∧
      (bits i : ℝ) ≤ m i * R i ^ C ∧
      normalizedLogNorm (J i) / Real.log 2 ≤ m i * R i ^ C ∧
      normalizedLogNorm (G i) = 2 * (bits i * Real.log 2) +
        ((m₀ i * s₀ i : ℕ) : ℝ) * (2 * (bits i * Real.log 2) + normalizedLogNorm (J i))) :
    ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      2 * q i + t i * (discCost
        (G i : FractionalIdeal (nonZeroDivisors (𝓞 (F i))) (F i)) + Real.logb 2 3) ≤
      weight * (m i * D i ^ (2 * a) - floorLoss) ∧
      localBits i ≤ 10 * (m i * D i ^ (2 * a)) ∧
      2 * localBits i * (((m₀ i * s₀ i : ℕ) : ℝ) + 2) *
        ((0 : ℝ) + (0 + 1 : ℝ) * t i + 1) ≤ 29 * (m i * D i ^ (2 * a)) ∧
      m i * D i ^ (2 * a) * R i ^ (C + 4) ≤ m i * D i ^ (2 * a) * R i ^ (β - 1) ∧
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      q i + t i * (((m₀ i * s₀ i + 2 : ℕ) : ℝ) * (2 * bits i + height i / Real.log 2)) ≤
        m i * D i ^ (2 * a) * R i ^ (C + 4) := by
  have hz : ∀ᶠ i in l, (0 : ℝ) / Real.log 2 ≤ m i * R i ^ C := by
    filter_upwards [hp, tendsto_atTop.1 hR 1] with i hi h1
    have hm := zero_le_one.trans hi.1
    have hr0 := zero_le_one.trans h1
    rw [zero_div]
    positivity

  have h := naturalCost m D R localBits (fun _ => 0) q t m₀ s₀ bits F G J C (2 * a) weight floorLoss
    (by positivity) hw hC hR hr hq hp hz hc
  · filter_upwards [h, hp, hh, tendsto_atTop.1 hR 2] with i hi hpar hh' hR'
    have hd := hpar.2.1
    have hm := zero_le_one.trans hpar.1
    have hd0 := zero_le_one.trans hd
    have hr1 : 1 ≤ R i := by linarith
    have hr0 : 0 < R i := by linarith
    have hprec : 0 ≤ m i * D i ^ (2 * a) := by positivity
    refine ⟨hi.1, hi.2.1, hi.2.2.1, mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hprec, ?_⟩
    have hn : ((m₀ i * s₀ i + 2 : ℕ) : ℝ) ≤ R i := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hpar.2.2.2.2.1
    have hprod := mul_le_mul hpar.2.2.2.2.2 hn (Nat.cast_nonneg _) hr0.le
    have h1 := mul_le_mul_of_nonneg_left hh'
      (show 0 ≤ (t i : ℝ) * ((m₀ i * s₀ i + 2 : ℕ) : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ m i * D i ^ (2 * a) * R i ^ C by positivity)
    have h3 := mul_le_mul_of_nonneg_left (Real.one_le_rpow hr1 hC) hprec
    have h4 := mul_le_mul_of_nonneg_left
      (show 1 + R i * R i ≤ R i ^ (4 : ℕ) by
        nlinarith [sq_nonneg (R i ^ 2 - 2)]) (show 0 ≤ m i * D i ^ (2 * a) * R i ^ C by positivity)
    have h0 := hi.2.2.2
    simp only [zero_div, add_zero] at h0
    rw [Real.rpow_add hr0, show R i ^ (4 : ℝ) = R i ^ (4 : ℕ) by norm_num]
    linarith only [h0, h1, h2, h3, h4]
end Q484.Criterion
