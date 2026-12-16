import Q484.Tensor.JointGain

namespace Q484.Criterion
open Filter Asymptotics NumberField Q484.Readout Q484.Smooth Q484.Tensor

theorem naturalCost {ι : Type*} {l : Filter ι}
    (m D R localBits height : ι → ℝ) (q t m₀ s₀ bits : ι → ℕ)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (G J : ∀ i, Ideal (𝓞 (F i))) (C a weight floorLoss : ℝ)
    (ha : 0 < a) (hw : 0 < weight) (hC : 0 ≤ C)
    (hR : Tendsto R l atTop)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hq : (fun i => (q i : ℝ)) =o[l] (fun i => m i * D i ^ a))
    (hp : ∀ᶠ i in l, 1 ≤ m i ∧ 1 ≤ D i ∧ 0 ≤ localBits i ∧ localBits i ≤ m i * R i ^ C ∧
      ((m₀ i * s₀ i : ℕ) : ℝ) + 2 ≤ R i ∧ (t i : ℝ) ≤ R i)
    (hh : ∀ᶠ i in l, height i / Real.log 2 ≤ m i * R i ^ C)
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
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      q i + t i * (((m₀ i * s₀ i + 2 : ℕ) : ℝ) * (2 * bits i + height i / Real.log 2)) ≤
        m i * D i ^ a := by
  have hg := joint_gain m D R localBits q t m₀ s₀ bits F G J C a weight floorLoss
    ha hw hC hR hr hq hp hc
  have hpow := actual_gain_power m D R C a (1/10) ha (by norm_num) hR
    (hp.mono fun i h => And.intro (zero_le_one.trans h.1) h.2.1) hr
  filter_upwards [hg, hpow, hc, hp, hh, hq.bound (show (0:ℝ) < 1/2 by norm_num),
    tendsto_atTop.1 hR 1] with i hi hpow' hcar hpar hh' hq' hR'
  refine ⟨hi.1, hi.2.1, hi.2.2, ?_⟩
  obtain ⟨hd, hdisc, hb, _, _⟩ := hcar
  obtain ⟨hm, hD, _, _, hn, ht⟩ := hpar
  have hm' := zero_le_one.trans hm
  have hD' := zero_le_one.trans hD
  have hR0 := zero_le_one.trans hR'
  have hmp : 0 ≤ m i * R i ^ C := by positivity
  have hmD : 0 ≤ m i * D i ^ a := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hmD] at hq'
  have hn' : ((m₀ i * s₀ i + 2 : ℕ) : ℝ) ≤ R i := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hn
  have hu := mul_le_mul_of_nonneg_left (show 2 * (bits i : ℝ) + height i / Real.log 2 ≤
      3 * (m i * R i ^ C) by linarith) (Nat.cast_nonneg (α := ℝ) (m₀ i * s₀ i + 2))
  have hv := mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_right hn' (by positivity))) (Nat.cast_nonneg (α := ℝ) (t i))
  have hw' := hv.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hR' (n := 3)) hmp
  have h2 := mul_le_mul_of_nonneg_left
    (show R i ^ 2 ≤ R i ^ 3 by nlinarith [mul_nonneg (sq_nonneg (R i)) (sub_nonneg.mpr hR')]) hmp
  linarith only [hd, hdisc, hq', hw', h1, h2, hpow']

end Q484.Criterion
