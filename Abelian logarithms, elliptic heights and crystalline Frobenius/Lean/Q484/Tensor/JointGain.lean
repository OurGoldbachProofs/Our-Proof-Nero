import Q484.Tensor.ActualGain
import Q484.Smooth.IdealNorm

namespace Q484.Tensor
open Filter Asymptotics NumberField Q484.Readout Q484.Smooth

theorem joint_denominator_bits {F : Type} [Field F] [NumberField F]
    (G J : Ideal (𝓞 F)) (bits r : ℕ)
    (h : normalizedLogNorm G = 2 * (bits * Real.log 2) +
      (r : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J)) :
    Real.logb 2 (FractionalIdeal.absNorm
      (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℝ) / (Module.finrank ℚ F : ℝ) =
      2 * bits + (r : ℝ) * (2 * bits + normalizedLogNorm J / Real.log 2) := by
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, Real.logb, div_right_comm]
  change normalizedLogNorm G / Real.log 2 = _
  rw [h]
  have hl := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  field_simp
  <;> ring

theorem joint_gain {ι : Type*} {l : Filter ι}
    (m D R localBits : ι → ℝ) (q t m₀ s₀ bits : ι → ℕ)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (G J : ∀ i, Ideal (𝓞 (F i))) (C a weight floorLoss : ℝ)
    (ha : 0 < a) (hw : 0 < weight) (hC : 0 ≤ C)
    (hR : Tendsto R l atTop)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hq : (fun i => (q i : ℝ)) =o[l] (fun i => m i * D i ^ a))
    (hp : ∀ᶠ i in l, 1 ≤ m i ∧ 1 ≤ D i ∧ 0 ≤ localBits i ∧ localBits i ≤ m i * R i ^ C ∧
      ((m₀ i * s₀ i : ℕ) : ℝ) + 2 ≤ R i ∧ (t i : ℝ) ≤ R i)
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
        ((0 : ℝ) + (0 + 1 : ℝ) * t i + 1) ≤ 29 * (m i * D i ^ a) := by
  have aux : ∀ᶠ i in l, 2 * (m i * R i ^ C) ≤ m i * R i ^ (C + 2) ∧
      3 * R i * (m i * R i ^ C) ≤ m i * R i ^ (C + 2) := by
    filter_upwards [hp, tendsto_atTop.1 hR 3] with i hi h3
    have hm := zero_le_one.trans hi.1
    have hpos : 0 < R i := by linarith
    rw [Real.rpow_add hpos, show R i ^ (2 : ℝ) = R i ^ (2 : ℕ) by norm_num]
    have h := mul_le_mul_of_nonneg_right (show 3 * R i ≤ R i ^ 2 by nlinarith)
      (show 0 ≤ m i * R i ^ C by positivity)
    have hh := mul_le_mul_of_nonneg_right h3 (show 0 ≤ m i * R i ^ C by positivity)
    constructor <;> linarith [show 0 ≤ m i * R i ^ C by positivity]
  have hg := actual_gain m D R (fun i => 2 * localBits i) q t (fun _ => 0)
    (fun i => m₀ i * s₀ i) F G (C + 2) a weight floorLoss ha hw hR hr hq
  have hpos := hp.mono fun i h => And.intro (zero_le_one.trans h.1) h.2.1
  have hsmall := actual_gain_power m D R C a 1 ha zero_lt_one hR hpos hr
  suffices H : ∀ᶠ i in l,
      Real.logb 2 (Module.finrank ℚ (F i) : ℝ) +
      Real.logb 2 |(NumberField.discr (F i) : ℝ)| / (Module.finrank ℚ (F i) : ℝ) +
      2 * q i + t i * (discCost
        (G i : FractionalIdeal (nonZeroDivisors (𝓞 (F i))) (F i)) + Real.logb 2 3) ≤
      weight * (m i * D i ^ a - floorLoss) ∧
      2 * localBits i * (((m₀ i * s₀ i : ℕ) : ℝ) + 2) *
        ((0 : ℝ) + (0 + 1 : ℝ) * t i + 1) ≤ 29 * (m i * D i ^ a) by
    filter_upwards [H, hsmall, hp, tendsto_atTop.1 hR 1] with i hi hs hh h1
    refine ⟨hi.1, ?_, hi.2⟩
    have hl := hh.2.2.1
    have hu := hh.2.2.2.1
    linarith [le_mul_of_one_le_right (hl.trans hu) (one_le_pow₀ h1 (n := 3))]
  simp only [Nat.cast_zero] at hg
  refine hg ?_ ?_ (by positivity)
  · filter_upwards [hp, aux, tendsto_atTop.1 hR 1] with i hi h h1
    obtain ⟨hm, hd, hl, hu, hlen, ht⟩ := hi
    exact ⟨hm, hd, by positivity, by linarith [h.1], hlen, by linarith, ht⟩
  · filter_upwards [hp, hc, aux] with i hi hh h
    obtain ⟨hdeg, hdisc, hb, hj, hlog⟩ := hh
    have hn := Nat.cast_nonneg (α := ℝ) (bits i)
    refine ⟨by linarith [h.1], by linarith [h.1], ?_⟩
    rw [joint_denominator_bits (G i) (J i) (bits i) (m₀ i * s₀ i) hlog]
    have h1 := mul_le_mul_of_nonneg_left (show 2 * (bits i : ℝ) +
      normalizedLogNorm (J i) / Real.log 2 ≤ 3 * (m i * R i ^ C) by linarith)
      (Nat.cast_nonneg (α := ℝ) (m₀ i * s₀ i))
    have h2 := mul_le_mul_of_nonneg_right hi.2.2.2.2.1 (hn.trans hb)
    linarith [h.2]

end Q484.Tensor
