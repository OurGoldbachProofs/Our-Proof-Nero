import Q484.CompareFull.HeightScale

namespace Q484.CompareFull
open Q484.Scales Q484.Smooth Filter
open scoped NumberField
set_option maxHeartbeats 1600000

private theorem principalPositiveHeight {K : Type} [Field K] [NumberField K]
    (G : Ideal (𝓞 K)) : 0 ≤ normalizedLogNorm G / Real.log 2 := by
  have hlog : 0 ≤ Real.log (Ideal.absNorm G : ℝ) := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm G) with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm G from h))
  exact div_nonneg (div_nonneg hlog (Nat.cast_nonneg _)) (Real.log_pos (by norm_num)).le

private theorem principalUniformBound {U M T bits r : ℕ} {a : ℝ}
    (hu : 1 ≤ U) (hr : r ≤ 2^U) (hbits : 2*U+2*M+T+1+2 ≤ bits)
    (ha : ((bits*(8*U):ℕ):ℝ) ≤ a) :
    2^M + 2 / (2 : ℝ)^bits ≤ (2:ℝ)^a ∧
    (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits) ≤ (2:ℝ)^a ∧
    1 + 2 / (2 : ℝ)^bits ≤ (2:ℝ)^a := by
  let W := (2 : ℝ)^bits
  have hW : 4 ≤ W := (show (4 : ℝ) ≤ 2^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : 1 ≤ W := by linarith
  have h0 : 0 ≤ W := zero_le_one.trans h1
  have he : 2 / (2 : ℝ)^bits ≤ 2 := div_le_self (by norm_num) h1
  have hz : 1 + 2 / (2 : ℝ)^bits ≤ W := by linarith
  have add (j : ℕ) (hj : j + 2 ≤ bits) : (2 : ℝ)^j + 2 / (2 : ℝ)^bits ≤ W := by
    have hj' : (2 : ℝ)^(j+2) ≤ W := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_add] at hj'
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  have hr' : (r : ℝ) ≤ W :=
    (show (r : ℝ) ≤ 2^U by exact_mod_cast hr).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc : W^3 ≤ (2:ℝ)^a := by
    refine (pow_le_pow_right₀ h1 (show 3 ≤ 8*U by omega)).trans ?_
    unfold W
    rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have hw : W ≤ (2:ℝ)^a := (show W ≤ W^3 by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)).trans hc
  refine ⟨(add M (by omega)).trans hw, ?_, hz.trans hw⟩
  refine (mul_le_mul (mul_le_mul hr' hz (by positivity) h0) (add _ hbits)
    (by positivity) (mul_nonneg h0 h0)).trans ?_
  rw [show W * W * W = W^3 by ring]
  exact hc

/-- The same bit allocation controls the absolute height of every read entry
and the two endpoint matrices, corrections and scalar word coefficients. -/
theorem principalNumerics {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ i in atTop,
    let m := seq i
    let U := auxU k m
    let R := smoothR m
    ∀ {K : Type} [Field K] [NumberField K] {n r : ℕ} {W budget : ℝ}
      {J G : Ideal (𝓞 K)},
      let M := gridM U ⌊W⌋₊
      let T := gridT U ⌈budget⌉₊
      let bits := gridBits U ⌊W⌋₊ ⌈budget⌉₊
      let height := (m:ℝ)*R^(b+1)
      n+1 ≤ U → W ≤ (m:ℝ)*R^b → budget ≤ (m:ℝ)*R^b →
      normalizedLogNorm J ≤ budget * Real.log 2 →
      normalizedLogNorm G = 2*(bits*Real.log 2)+(n:ℝ)*(2*(bits*Real.log 2)+normalizedLogNorm J) →
      r ≤ 2^U → 2*U+2*M+T+1+2 ≤ bits →
      normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ) ≤ height ∧
      2^M + 2 / (2 : ℝ)^bits ≤ (2:ℝ)^height ∧
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits) ≤ (2:ℝ)^height ∧
      1 + 2 / (2 : ℝ)^bits ≤ (2:ℝ)^height := by
  filter_upwards [heightScale scale hk hb] with i scale'
  intro m U R K _ _ n r W budget J G M T bits height hn hW hbudget hj hg hr hbits
  have hh := scale' hn hW hbudget hj hg
  exact ⟨hh, principalUniformBound (by omega : 1 ≤ U) hr hbits
    ((le_add_of_nonneg_left (principalPositiveHeight G)).trans hh)⟩

end Q484.CompareFull
